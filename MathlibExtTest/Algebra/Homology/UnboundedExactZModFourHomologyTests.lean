/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.UnboundedExactFunctorFamilies
public import MathlibExt.Algebra.Homology.UnboundedExactFunctorCycles
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Ordinary unbounded homology and noninvertible coefficient maps over ZMod four

The client uses only ordinary complexes and native degreewise homology.
Multiplication by two is nonzero and square-zero on the actual homology object;
multiplication by three is an involution. The exact faithful forgetful functor
detects their quasi-isomorphism behavior. A family places the same module in
every integer degree, with no common lower or upper support bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex.UnboundedExactZModFour

/-- **Original integer-module category.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\) in universe \(0\).

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ

/-- **Original coefficient module.**

Let \(M=\mathbb Z/4\mathbb Z\), with its native integer action.

Source: derived here.
-/
abbrev coefficientModule : C := ModuleCat.of ℤ (ZMod 4)

/-- **Ordinary complex concentrated in an arbitrary integer degree.**

For \(n\in\mathbb Z\), let \(P_n=M[n]\), the native single \(c=\mathrm{up}(\mathbb Z)\)
complex, without a bounded-derived-category object.

Source: derived here.
-/
def originalComplex (n : ℤ) : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) n).obj coefficientModule

/-- **Actual multiplication coefficient in an arbitrary degree.**

For \(a\in\mathbb Z\), the original map is
\(m_{a,n}=\mathrm{single}_n(a\,1_M):P_n\to P_n\).

Source: derived here.
-/
def coefficient (a n : ℤ) : originalComplex n ⟶ originalComplex n :=
  (HomologicalComplex.single C (.up ℤ) n).map ((a : ℤ) • 𝟙 coefficientModule)

/-- **Actual ordinary homology coordinate.**

The native comparison is \(\epsilon_n:H^n(P_n)\simeq M\).

Source: derived here.
-/
def originalHomologyIso (n : ℤ) : (originalComplex n).homology n ≅ coefficientModule :=
  HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n coefficientModule

/-- **Original homology coefficient readout.**

For an actual \(f:P_n\to P_n\), define
\(R_n(f)=\epsilon_n\circ H^n(f)\circ\epsilon_n^{-1}:M\to M\).

Source: derived here.
-/
def homologyReadout (n : ℤ) (f : originalComplex n ⟶ originalComplex n) :
    coefficientModule ⟶ coefficientModule :=
  (originalHomologyIso n).inv ≫ homologyMap f n ≫ (originalHomologyIso n).hom

/-- **Actual scalar action on original homology.**

The ordinary coordinate satisfies \(R_n(m_{a,n})=a\,1_M\).

Source: derived here.
-/
theorem homologyReadout_coefficient (a n : ℤ) :
    homologyReadout n (coefficient a n) = (a : ℤ) • 𝟙 coefficientModule := by
  unfold homologyReadout coefficient originalHomologyIso originalComplex
  rw [HomologicalComplex.singleObjHomologySelfIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- **Zero original homology readout.**

The native coordinate satisfies \(R_n(0)=0\).

Source: derived here.
-/
theorem homologyReadout_zero (n : ℤ) :
    homologyReadout n (0 : originalComplex n ⟶ originalComplex n) = 0 := by
  simp [homologyReadout]

/-- **Nonzero multiplication by two on the original module.**

The original endomorphism satisfies \(2\,1_M\ne0\).

Source: derived here.
-/
theorem two_id_ne_zero : (2 : ℤ) • 𝟙 coefficientModule ≠ 0 := by
  intro h
  have hh := congrArg (fun f : coefficientModule ⟶ coefficientModule =>
    f.hom (1 : ZMod 4)) h
  change (2 : ℤ) • (1 : ZMod 4) = 0 at hh
  norm_num [zsmul_eq_mul] at hh

/-- **Multiplication by two has zero square.**

The actual coefficient-module endomorphism satisfies
\((2\,1_M)\circ(2\,1_M)=0\).

Source: derived here.
-/
theorem two_id_square_zero :
    ((2 : ℤ) • 𝟙 coefficientModule) ≫ ((2 : ℤ) • 𝟙 coefficientModule) = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (2 : ℤ) • ((2 : ℤ) • (x : ZMod 4)) = 0
  norm_num [zsmul_eq_mul]

/-- **Actual coefficient two is nonzero in every original degree.**

For each \(n\), the original complex map satisfies \(m_{2,n}\ne0\).

Source: derived here.
-/
theorem coefficient_two_ne_zero (n : ℤ) : coefficient 2 n ≠ 0 := by
  intro h
  have hh := congrArg (homologyReadout n) h
  rw [homologyReadout_coefficient, homologyReadout_zero] at hh
  exact two_id_ne_zero hh

/-- **Actual original coefficient two has zero square.**

For each \(n\), the original maps satisfy \(m_{2,n}\circ m_{2,n}=0\).

Source: derived here.
-/
theorem coefficient_two_square_zero (n : ℤ) :
    coefficient 2 n ≫ coefficient 2 n = 0 := by
  rw [coefficient, ← Functor.map_comp, two_id_square_zero, Functor.map_zero]

/-- **Original homology is a nonzero object.**

For every \(n\), \(H^n(P_n)\) is nonzero, as its native coordinate is \(M\).

Source: derived here.
-/
theorem original_homology_not_isZero (n : ℤ) : ¬ IsZero ((originalComplex n).homology n) := by
  intro h
  have hm := h.of_iso (originalHomologyIso n).symm
  have hh := hm.eq_of_src (𝟙 coefficientModule) 0
  have h1 := congrArg (fun f : coefficientModule ⟶ coefficientModule =>
    f.hom (1 : ZMod 4)) hh
  change (1 : ZMod 4) = 0 at h1
  norm_num at h1

/-- **Actual ordinary homology map of coefficient two is nonzero.**

For every \(n\), \(H^n(m_{2,n})\ne0\).

Source: derived here.
-/
theorem homologyMap_two_ne_zero (n : ℤ) : homologyMap (coefficient 2 n) n ≠ 0 := by
  intro h
  have hh := congrArg (fun f => (originalHomologyIso n).inv ≫ f ≫
    (originalHomologyIso n).hom) h
  have hc : (2 : ℤ) • 𝟙 coefficientModule = 0 := by
    simpa only [← homologyReadout_coefficient 2 n, homologyReadout, comp_zero, zero_comp]
      using hh
  exact two_id_ne_zero hc

/-- **Actual homology scalar two is not invertible.**

For each \(n\), the ordinary homology map \(H^n(m_{2,n})\) is not an isomorphism.

Source: derived here.
-/
theorem homologyMap_two_not_isIso (n : ℤ) :
    ¬ IsIso (homologyMap (coefficient 2 n) n) := by
  intro h
  letI := h
  have hsq : homologyMap (coefficient 2 n) n ≫ homologyMap (coefficient 2 n) n = 0 := by
    rw [← homologyMap_comp, coefficient_two_square_zero, homologyMap_zero]
  have hz : homologyMap (coefficient 2 n) n = 0 :=
    (cancel_epi (homologyMap (coefficient 2 n) n)).1 (by simpa using hsq)
  exact homologyMap_two_ne_zero n hz

/-- **Actual coefficient two fails the ordinary quasi-isomorphism criterion.**

For each \(n\), \(m_{2,n}\notin\mathrm{QI}\).

Source: derived here.
-/
theorem coefficient_two_not_quasiIso (n : ℤ) : ¬ QuasiIso (coefficient 2 n) := by
  intro h
  letI := h
  haveI : QuasiIsoAt (coefficient 2 n) n := inferInstance
  haveI : IsIso (homologyMap (coefficient 2 n) n) :=
    (quasiIsoAt_iff_isIso_homologyMap (coefficient 2 n) n).1 inferInstance
  exact homologyMap_two_not_isIso n inferInstance

/-- **Multiplication by three is an original involution.**

The actual module endomorphism satisfies
\((3\,1_M)\circ(3\,1_M)=1_M\).

Source: derived here.
-/
theorem three_id_square :
    ((3 : ℤ) • 𝟙 coefficientModule) ≫ ((3 : ℤ) • 𝟙 coefficientModule) =
      𝟙 coefficientModule := by
  apply ModuleCat.hom_ext
  ext x
  change (3 : ℤ) • ((3 : ℤ) • (x : ZMod 4)) = x
  norm_num [zsmul_eq_mul]

/-- **Actual coefficient three is an original involution.**

For every \(n\), \(m_{3,n}\circ m_{3,n}=1_{P_n}\).

Source: derived here.
-/
theorem coefficient_three_square (n : ℤ) :
    coefficient 3 n ≫ coefficient 3 n = 𝟙 (originalComplex n) := by
  rw [coefficient, ← Functor.map_comp, three_id_square, Functor.map_id]

/-- **Actual coefficient three is invertible.**

For every \(n\), \(m_{3,n}\in\mathrm{Iso}\), with itself as inverse.

Source: derived here.
-/
theorem coefficient_three_isIso (n : ℤ) : IsIso (coefficient 3 n) :=
  ⟨coefficient 3 n, coefficient_three_square n, coefficient_three_square n⟩

/-- **Actual coefficient three is an ordinary quasi-isomorphism.**

For every \(n\), \(m_{3,n}\in\mathrm{QI}\).

Source: derived here.
-/
theorem coefficient_three_quasiIso (n : ℤ) : QuasiIso (coefficient 3 n) := by
  haveI := coefficient_three_isIso n
  infer_instance

/-- **Exact faithful coefficient functor for ordinary complexes.**

Let \(V:\mathrm{Mod}_{\mathbb Z}\to\mathrm{Ab}\) be the native forgetful functor.

Source: derived here.
-/
abbrev exactForget : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat.{0}

/-- **Mapped coefficient two retains failure of quasi-isomorphism.**

For every \(n\), the actual ordinary mapped map \(V_c(m_{2,n})\) is not a
quasi-isomorphism.

Source: derived here.
-/
theorem mapped_two_not_quasiIso (n : ℤ) :
    ¬ QuasiIso ((exactForget.mapHomologicalComplex (.up ℤ)).map (coefficient 2 n)) := by
  rw [HomologicalComplex.quasiIso_map_iff_of_faithful_preservesHomology]
  exact coefficient_two_not_quasiIso n

/-- **Mapped coefficient three retains quasi-isomorphism.**

For every \(n\), \(V_c(m_{3,n})\) is an ordinary quasi-isomorphism.

Source: derived here.
-/
theorem mapped_three_quasiIso (n : ℤ) :
    QuasiIso ((exactForget.mapHomologicalComplex (.up ℤ)).map (coefficient 3 n)) := by
  rw [HomologicalComplex.quasiIso_map_iff_of_faithful_preservesHomology]
  exact coefficient_three_quasiIso n

/-- **Original homology readout on residue one under coefficient two.**

For every \(n\), \(R_n(m_{2,n})(1)=2\).

Source: derived here.
-/
theorem readout_two_one (n : ℤ) :
    (homologyReadout n (coefficient 2 n)).hom (1 : ZMod 4) = 2 := by
  rw [homologyReadout_coefficient]
  change (2 : ℤ) • (1 : ZMod 4) = 2
  norm_num [zsmul_eq_mul]

/-- **Original homology readout kills residue two.**

For every \(n\), \(R_n(m_{2,n})(2)=0\).

Source: derived here.
-/
theorem readout_two_two (n : ℤ) :
    (homologyReadout n (coefficient 2 n)).hom (2 : ZMod 4) = 0 := by
  rw [homologyReadout_coefficient]
  change (2 : ℤ) • (2 : ZMod 4) = 0
  norm_num [zsmul_eq_mul]

/-- **Original homology readout on residue one under coefficient three.**

For every \(n\), \(R_n(m_{3,n})(1)=3\).

Source: derived here.
-/
theorem readout_three_one (n : ℤ) :
    (homologyReadout n (coefficient 3 n)).hom (1 : ZMod 4) = 3 := by
  rw [homologyReadout_coefficient]
  change (3 : ℤ) • (1 : ZMod 4) = 3
  norm_num [zsmul_eq_mul]

/-- **Original complexes occur in every integer degree.**

The degreewise family \(n\mapsto P_n\) has nonzero homology in each selected
degree \(n\). This is an ordinary complex family, not a common bounded model.

Source: derived here.
-/
theorem every_integer_degree_has_nonzero_original_homology :
    ∀ n : ℤ, ¬ IsZero ((originalComplex n).homology n) :=
  original_homology_not_isZero

/-- **The ordinary family has no common lower homology bound.**

For every integer \(b\), some original member has nonzero homology in a degree
\(n<b\).

Source: derived here.
-/
theorem no_common_lower_homology_bound (b : ℤ) :
    ∃ n : ℤ, n < b ∧ ¬ IsZero ((originalComplex n).homology n) :=
  ⟨b - 1, by omega, original_homology_not_isZero (b - 1)⟩

/-- **The ordinary family has no common upper homology bound.**

For every integer \(b\), some original member has nonzero homology in a degree
\(b<n\).

Source: derived here.
-/
theorem no_common_upper_homology_bound (b : ℤ) :
    ∃ n : ℤ, b < n ∧ ¬ IsZero ((originalComplex n).homology n) :=
  ⟨b + 1, by omega, original_homology_not_isZero (b + 1)⟩

/-- **The actual mapped ordinary family retains nonzero homology.**

For every \(n\), \(H^n(V_cP_n)\ne0\).

Source: derived here.
-/
theorem mapped_original_homology_not_isZero (n : ℤ) :
    ¬ IsZero (((exactForget.mapHomologicalComplex (.up ℤ)).obj
      (originalComplex n)).homology n) := by
  rw [CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful]
  exact original_homology_not_isZero n

/-- **Mapped ordinary family has no common lower homology bound.**

For every \(b\), an actual mapped member has nonzero homology in a degree \(n<b\).

Source: derived here.
-/
theorem mapped_no_common_lower_homology_bound (b : ℤ) :
    ∃ n : ℤ, n < b ∧
      ¬ IsZero (((exactForget.mapHomologicalComplex (.up ℤ)).obj
        (originalComplex n)).homology n) :=
  ⟨b - 1, by omega, mapped_original_homology_not_isZero (b - 1)⟩

/-- **Mapped ordinary family has no common upper homology bound.**

For every \(b\), an actual mapped member has nonzero homology in a degree \(b<n\).

Source: derived here.
-/
theorem mapped_no_common_upper_homology_bound (b : ℤ) :
    ∃ n : ℤ, b < n ∧
      ¬ IsZero (((exactForget.mapHomologicalComplex (.up ℤ)).obj
        (originalComplex n)).homology n) :=
  ⟨b + 1, by omega, mapped_original_homology_not_isZero (b + 1)⟩

end HomologicalComplex.UnboundedExactZModFour
