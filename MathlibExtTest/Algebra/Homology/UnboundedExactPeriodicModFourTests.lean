/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.UnboundedExactFunctorDetection
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# An ordinary unbounded periodic exact complex

The original complex has ZMod four in every integer degree and multiplication by
two as every adjacent differential. It is exact, although every term and every
adjacent differential is nonzero. Scalar two is a nonzero square-zero cochain
endomorphism, and scalar three is an involution. The exact faithful forgetful
functor retains ordinary acyclicity and quasi-isomorphism detection.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.UnboundedExactPeriodicModFour

/-- **Original integer-module category.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\) in universe \(0\).

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ

/-- **Original periodic coefficient module.**

Let \(M=\mathbb Z/4\mathbb Z\), with its standard integer action.

Source: derived here.
-/
abbrev coefficientModule : C := ModuleCat.of ℤ (ZMod 4)

/-- **Original nonzero identity of the periodic module.**

The native module satisfies \(1_M\ne0\).

Source: derived here.
-/
theorem coefficientModule_id_ne_zero : (𝟙 coefficientModule) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : coefficientModule ⟶ coefficientModule =>
    f.hom (1 : ZMod 4)) h
  change (1 : ZMod 4) = 0 at hh
  norm_num at hh

/-- **Original adjacent differential.**

The original differential is \(d=2\,1_M:M\to M\).

Source: derived here.
-/
def differential : coefficientModule ⟶ coefficientModule := (2 : ℤ) • 𝟙 _

/-- **Original differential has zero square.**

The actual differential satisfies \(d\circ d=0\).

Source: derived here.
-/
theorem differential_square_zero : differential ≫ differential = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (2 : ℤ) • ((2 : ℤ) • (x : ZMod 4)) = 0
  norm_num [zsmul_eq_mul]

/-- **Original differential is nonzero.**

The actual \(d=2\,1_M\) satisfies \(d\ne0\).

Source: derived here.
-/
theorem differential_ne_zero : differential ≠ 0 := by
  intro h
  have hh := congrArg (fun f : coefficientModule ⟶ coefficientModule =>
    f.hom (1 : ZMod 4)) h
  change (2 : ℤ) • (1 : ZMod 4) = 0 at hh
  norm_num [zsmul_eq_mul] at hh

/-- **Original integer-periodic complex.**

The native ordinary complex \(K\) satisfies
\(K^n=M\), \(d_K^{n,n+1}=d\), for every \(n\in\mathbb Z\).

Source: derived here.
-/
def originalComplex : CochainComplex C ℤ :=
  CochainComplex.of (fun _ => coefficientModule) (fun _ => differential)
    (fun _ => differential_square_zero)

/-- **Original term of the periodic complex.**

For every integer \(n\), \(K^n=M\).

Source: derived here.
-/
@[simp]
theorem originalComplex_X (n : ℤ) : originalComplex.X n = coefficientModule :=
  rfl

/-- **Original adjacent periodic differential.**

For every integer \(n\), \(d_K^{n,n+1}=d\).

Source: derived here.
-/
@[simp]
theorem originalComplex_d (n : ℤ) : originalComplex.d n (n + 1) = differential :=
  CochainComplex.of_d _ _ n

/-- **Every original periodic term is nonzero.**

For every integer \(n\), \(K^n\) is a nonzero object.

Source: derived here.
-/
theorem originalComplex_term_not_isZero (n : ℤ) : ¬ IsZero (originalComplex.X n) := by
  intro h
  exact coefficientModule_id_ne_zero (h.eq_of_src _ _)

/-- **Every original adjacent differential is nonzero.**

For every integer \(n\), \(d_K^{n,n+1}\ne0\).

Source: derived here.
-/
theorem originalComplex_d_ne_zero (n : ℤ) : originalComplex.d n (n + 1) ≠ 0 := by
  rw [originalComplex_d]
  exact differential_ne_zero

/-- **Native image-kernel equality of the periodic differential.**

The original short complex \(M\xrightarrow dM\xrightarrow dM\) is exact:
an element killed by \(d\) is the image of an original module element.

Source: derived here.
-/
theorem differential_shortComplex_exact :
    (ShortComplex.mk differential differential differential_square_zero).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (2 : ℤ) • (x : ZMod 4) = 0 at hx
  fin_cases x
  · exact ⟨0, by rfl⟩
  · norm_num [zsmul_eq_mul] at hx
  · exact ⟨1, by norm_num [differential, zsmul_eq_mul]⟩
  · norm_num [zsmul_eq_mul] at hx

/-- **Original periodic complex is exact in every degree.**

For every integer \(n\), the actual complex \(K\) is exact at \(n\).

Source: derived here.
-/
theorem originalComplex_exactAt (n : ℤ) : originalComplex.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' originalComplex (i := n - 1) (j := n) (k := n + 1)
    ((ComplexShape.up ℤ).prev_eq' (show (n - 1) + 1 = n by omega))
    ((ComplexShape.up ℤ).next_eq' (show n + 1 = n + 1 from rfl))]
  change (ShortComplex.mk (originalComplex.d (n - 1) n)
    (originalComplex.d n (n + 1)) _).Exact
  have hprev : originalComplex.d (n - 1) n = differential := by
    simpa using originalComplex_d (n - 1)
  rw [hprev, originalComplex_d]
  exact differential_shortComplex_exact

/-- **Original periodic complex is acyclic.**

The actual, unbounded complex satisfies \(K\) acyclic.

Source: derived here.
-/
theorem originalComplex_acyclic : originalComplex.Acyclic :=
  originalComplex_exactAt

/-- **Original periodic homology vanishes.**

For every integer \(n\), \(H^nK=0\) as an object.

Source: derived here.
-/
theorem originalComplex_homology_isZero (n : ℤ) : IsZero (originalComplex.homology n) :=
  (originalComplex_exactAt n).isZero_homology

/-- **Original periodic complex has no lower term bound.**

For every integer \(b\), an original nonzero term occurs in a degree \(n<b\).

Source: derived here.
-/
theorem no_lower_term_bound (b : ℤ) :
    ∃ n : ℤ, n < b ∧ ¬ IsZero (originalComplex.X n) :=
  ⟨b - 1, by omega, originalComplex_term_not_isZero (b - 1)⟩

/-- **Original periodic complex has no upper term bound.**

For every integer \(b\), an original nonzero term occurs in a degree \(b<n\).

Source: derived here.
-/
theorem no_upper_term_bound (b : ℤ) :
    ∃ n : ℤ, b < n ∧ ¬ IsZero (originalComplex.X n) :=
  ⟨b + 1, by omega, originalComplex_term_not_isZero (b + 1)⟩

/-- **Original scalar cochain endomorphism.**

For \(a\in\mathbb Z\), define \(m_a=a\,1_K\).

Source: derived here.
-/
def coefficient (a : ℤ) : originalComplex ⟶ originalComplex := (a : ℤ) • 𝟙 _

/-- **Original scalar coefficient is read in every degree.**

For all integers \(a,n\), \(m_a^n=a\,1_M\).

Source: derived here.
-/
@[simp]
theorem coefficient_f (a n : ℤ) : (coefficient a).f n = (a : ℤ) • 𝟙 coefficientModule :=
  rfl

/-- **Original scalar two is nonzero.**

The actual periodic cochain map satisfies \(m_2\ne0\).

Source: derived here.
-/
theorem coefficient_two_ne_zero : coefficient 2 ≠ 0 := by
  intro h
  have hh := congrArg (fun f : originalComplex ⟶ originalComplex => f.f 0) h
  exact differential_ne_zero (by simpa [differential] using hh)

/-- **Original scalar two has zero square.**

The original periodic map satisfies \(m_2\circ m_2=0\).

Source: derived here.
-/
theorem coefficient_two_square_zero : coefficient 2 ≫ coefficient 2 = 0 := by
  ext n
  simpa only [HomologicalComplex.comp_f, coefficient_f, HomologicalComplex.zero_f, differential]
    using differential_square_zero

/-- **Original scalar three is an involution.**

The actual periodic map satisfies \(m_3\circ m_3=1_K\).

Source: derived here.
-/
theorem coefficient_three_square : coefficient 3 ≫ coefficient 3 = 𝟙 originalComplex := by
  ext n x
  change (3 : ℤ) • ((3 : ℤ) • (x : ZMod 4)) = x
  norm_num [zsmul_eq_mul]

/-- **Original scalar three is an isomorphism.**

The actual periodic coefficient satisfies \(m_3\in\mathrm{Iso}\).

Source: derived here.
-/
theorem coefficient_three_isIso : IsIso (coefficient 3) :=
  ⟨coefficient 3, coefficient_three_square, coefficient_three_square⟩

/-- **Every original periodic coefficient is a quasi-isomorphism.**

For every \(a\), \(m_a\in\mathrm{QI}\), since all source and target homology objects
are zero.

Source: derived here.
-/
theorem coefficient_quasiIso (a : ℤ) : QuasiIso (coefficient a) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (originalComplex_homology_isZero n).isIso
    (originalComplex_homology_isZero n) _

/-- **Exact faithful coefficient functor for ordinary periodic complexes.**

Let \(V:\mathrm{Mod}_{\mathbb Z}\to\mathrm{Ab}\) be the native forgetful functor.

Source: derived here.
-/
abbrev exactForget : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat.{0}

/-- **Actual mapped periodic complex is acyclic.**

The ordinary unbounded image \(V_cK\) is acyclic.

Source: derived here.
-/
theorem mapped_originalComplex_acyclic :
    ((exactForget.mapHomologicalComplex (.up ℤ)).obj originalComplex).Acyclic := by
  rw [HomologicalComplex.acyclic_map_iff_of_faithful_preservesHomology]
  exact originalComplex_acyclic

/-- **Actual mapped scalar two retains quasi-isomorphism.**

The original mapped coefficient \(V_c(m_2)\) is a quasi-isomorphism.

Source: derived here.
-/
theorem mapped_two_quasiIso :
    QuasiIso ((exactForget.mapHomologicalComplex (.up ℤ)).map (coefficient 2)) := by
  rw [HomologicalComplex.quasiIso_map_iff_of_faithful_preservesHomology]
  exact coefficient_quasiIso 2

/-- **Actual mapped scalar three retains quasi-isomorphism.**

The original mapped coefficient \(V_c(m_3)\) is a quasi-isomorphism.

Source: derived here.
-/
theorem mapped_three_quasiIso :
    QuasiIso ((exactForget.mapHomologicalComplex (.up ℤ)).map (coefficient 3)) := by
  rw [HomologicalComplex.quasiIso_map_iff_of_faithful_preservesHomology]
  exact coefficient_quasiIso 3

end CochainComplex.UnboundedExactPeriodicModFour
