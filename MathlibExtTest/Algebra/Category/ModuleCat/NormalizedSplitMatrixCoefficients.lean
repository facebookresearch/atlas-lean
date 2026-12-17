/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyCoefficientComparison
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Noncommuting source matrices and a noninvertible additive coefficient

Let \(R=\mathbb Z/4\), \(M=R^2\), and let the integer-indexed complex
have term \(M\) in every degree, differential \(d_1=1_M\), and all other
differentials zero. Its actual degree-one inverse is the same identity in
degree zero and zero elsewhere. The existing native constructor gives the
splitting used in every comparison below.

The two unipotent matrices \(A(y,z)=(y+z,z)\) and \(B(y,z)=(y,y+z)\)
induce compatible original complex maps and do not commute. The native integer
restriction functor and its scalar-two transformation give both original
coefficient routes. Scalar two is nonzero, nonidentity and noninvertible,
with square zero. The source matrices remain noncommuting on actual ordinary
homology in degree two.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.NormalizedSplitMatrixCoefficients

/-- **The modular rank-two coefficient module.** Let \(R=\mathbb Z/4\),
\(C=\operatorname{Mod}_R\), and \(M=R^2\) with its coordinatewise action.
Both module carriers lie in the smallest universe.

Source: derived here. -/
abbrev M : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4 × ZMod 4)

private abbrev C := ModuleCat.{0} (ZMod 4)

/-- **The single original nonzero differential.** For \(M=(\mathbb Z/4)^2\)
and \(n\in\mathbb Z\), set \(d_n=1_M\) for \(n=0\) and zero otherwise.
In the native chain complex this is the differential from degree \(n+1\) to \(n\).

Source: derived here. -/
def differential (n : ℤ) : M ⟶ M := if n = 0 then 𝟙 M else 0

private theorem differential_square (n : ℤ) :
    differential (n + 1) ≫ differential n = 0 := by
  by_cases hn : n = 0
  · subst n
    simp [differential]
  · simp [differential, hn]

/-- **The actual integer-indexed modular complex.** Its terms are
\(K_n=M=(\mathbb Z/4)^2\) for all \(n\), with \(d_1=1_M\) and all
other differentials zero. The native construction uses \(d_{n+1}d_n=0\).

Source: derived here. -/
def K : ChainComplex C ℤ :=
  ChainComplex.of (fun _ => M) differential differential_square

private theorem differential_inverse (n : ℤ) :
    K.d (n + 1) n = K.d (n + 1) n ≫ differential n ≫ K.d (n + 1) n := by
  simp only [K, ChainComplex.of_d]
  by_cases hn : n = 0 <;> simp [differential, hn]

/-- **The actual native degree-one splitting.** For the displayed \(K\),
the reverse map \(h_n:K_n\to K_{n+1}\) is \(d_n\), identity for
\(n=0\) and zero otherwise. The original \(dhd=d\) data gives the existing
native splitting, without a supplied splitting or image-model hypothesis.

Source: derived here. -/
def splitting : HomologicalComplex.Splitting K :=
  ChainComplex.splittingOfDegreeOneHom K differential differential_inverse

private theorem splitting_succ (n : ℤ) : splitting.hom n (n + 1) = differential n :=
  ChainComplex.splittingOfDegreeOneHom_hom_succ K differential differential_inverse n

/-- **The first original unipotent matrix.** On \(M=(\mathbb Z/4)^2\), the
actual linear endomorphism \(A\) is \(A(y,z)=(y+z,z)\).

Source: derived here. -/
def upper : M ⟶ M := ModuleCat.ofHom
  { toFun := fun x => (x.1 + x.2, x.2)
    map_add' := by intro x y; apply Prod.ext <;> simp [add_assoc, add_comm, add_left_comm]
    map_smul' := by intro r x; apply Prod.ext <;> simp [smul_add] }

/-- **The second original unipotent matrix.** On the same actual module
\(M=(\mathbb Z/4)^2\), the linear endomorphism \(B\) is \(B(y,z)=(y,y+z)\).

Source: derived here. -/
def lower : M ⟶ M := ModuleCat.ofHom
  { toFun := fun x => (x.1, x.1 + x.2)
    map_add' := by intro x y; apply Prod.ext <;> simp [add_assoc, add_comm, add_left_comm]
    map_smul' := by intro r x; apply Prod.ext <;> simp [smul_add] }

private def constantMap (a : M ⟶ M) : K ⟶ K :=
  ChainComplex.ofHom (fun _ => a) (by
    intro n
    simp only [K, ChainComplex.of_d]
    by_cases hn : n = 0 <;> simp [differential, hn])

private theorem constantMap_compatible (a : M ⟶ M) :
    HomologicalComplex.Splitting.Compatible splitting splitting (constantMap a) := by
  intro i j
  change splitting.hom i j ≫ a = a ≫ splitting.hom i j
  by_cases hij : j = i + 1
  · subst j
    rw [splitting_succ]
    by_cases hi : i = 0 <;> simp [differential, hi]
  · have hn : ¬ (ComplexShape.down ℤ).Rel j i := by
      intro h
      change i + 1 = j at h
      exact hij h.symm
    rw [splitting.zero i j hn]
    simp

/-- **The original source matrices do not commute.** On
\(M=(\mathbb Z/4)^2\), evaluating \(BA\) and \(AB\) at \((1,0)\)
gives first coordinates \(1\) and \(2\). The native endomorphisms are distinct.

Source: derived here. -/
theorem upper_lower_ne : upper ≫ lower ≠ lower ≫ upper := by
  intro h
  have hh := congrArg (fun f : M ⟶ M => (f.hom ((1 : ZMod 4), 0)).1) h
  change (1 : ZMod 4) = 2 at hh
  exact (by decide : (1 : ZMod 4) ≠ 2) hh

/-- **Both original complex maps preserve the actual normalized splitting.**
For the displayed integer complex \(K\) and its native splitting, the constant
maps defined by \(A,B\) are compatible with that splitting and its existing
standard normalization.

Source: derived here. -/
theorem matrices_preserve_normalization :
    HomologicalComplex.Splitting.Compatible splitting.normalize splitting.normalize
        (constantMap upper) ∧
      HomologicalComplex.Splitting.Compatible splitting.normalize splitting.normalize
        (constantMap lower) :=
  ⟨(constantMap_compatible upper).normalize, (constantMap_compatible lower).normalize⟩

private def stalkHomologyIso : K.homology 2 ≅ M :=
  (K.isoHomologyπ 3 2
    ((ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel 3 2 from rfl))
    (by simp [K, differential])).symm ≪≫
    K.iCyclesIso 2 1
      ((ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel 2 1 from rfl))
      (by simp [K, differential])

private theorem stalkHomologyIso_projection :
    K.homologyπ 2 ≫ stalkHomologyIso.hom = K.iCycles 2 := by
  change K.homologyπ 2 ≫ ((K.isoHomologyπ 3 2 _ _).inv ≫ (K.iCyclesIso 2 1 _ _).hom) = _
  rw [← Category.assoc, K.isoHomologyπ_hom_inv_id, Category.id_comp]
  rfl

private theorem stalkHomologyIso_naturality (φ : K ⟶ K) :
    homologyMap φ 2 ≫ stalkHomologyIso.hom = stalkHomologyIso.hom ≫ φ.f 2 := by
  apply (cancel_epi (K.homologyπ 2)).mp
  rw [← Category.assoc, homologyπ_naturality, Category.assoc,
    stalkHomologyIso_projection, cyclesMap_i, ← Category.assoc,
    stalkHomologyIso_projection]

/-- **The original matrices remain noncommuting on actual ordinary homology.**
For \(K\), degree two has the native chart \(H_2(K)\cong M\), since both
adjacent differentials vanish. Its actual homology maps induced by \(A,B\)
do not commute, with the same \((1,0)\) witness under this native chart.

Source: derived here. -/
theorem homology_matrices_ne :
    homologyMap (constantMap upper) 2 ≫ homologyMap (constantMap lower) 2 ≠
      homologyMap (constantMap lower) 2 ≫ homologyMap (constantMap upper) 2 := by
  intro h
  apply upper_lower_ne
  apply (cancel_epi stalkHomologyIso.hom).mp
  calc
    _ = (homologyMap (constantMap upper) 2 ≫ homologyMap (constantMap lower) 2) ≫
        stalkHomologyIso.hom := by
      rw [Category.assoc, stalkHomologyIso_naturality, ← Category.assoc,
        stalkHomologyIso_naturality, Category.assoc]
      rfl
    _ = (homologyMap (constantMap lower) 2 ≫ homologyMap (constantMap upper) 2) ≫
        stalkHomologyIso.hom := by rw [h]
    _ = _ := by
      rw [Category.assoc, stalkHomologyIso_naturality, ← Category.assoc,
        stalkHomologyIso_naturality, Category.assoc]
      rfl

/-- **The native additive integer coefficient functor.** Restriction along
\(\mathbb Z\to\mathbb Z/4\) sends the original \(R\)-modules and maps to
integer modules. The functor is the native restriction-of-scalars construction.

Source: derived here. -/
abbrev integerCoefficients : C ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod 4))

/-- **The original nonidentity coefficient transformation.** For the native
integer restriction functor \(F\), the actual natural transformation
\(\tau=2\cdot1_F\) has component multiplication by two on every original module.

Source: derived here. -/
def coefficient : integerCoefficients ⟶ integerCoefficients := 2 • 𝟙 integerCoefficients

private theorem coefficient_ne_zero : coefficient.app M ≠ 0 := by
  intro h
  have hh := congrArg
    (fun f : integerCoefficients.obj M ⟶ integerCoefficients.obj M =>
      (f.hom ((1 : ZMod 4), 0)).1) h
  change (2 : ℕ) • (1 : ZMod 4) = 0 at hh
  rw [nsmul_eq_mul, mul_one] at hh
  exact (by decide : (2 : ZMod 4) ≠ 0) hh

private theorem coefficient_ne_id : coefficient.app M ≠ 𝟙 (integerCoefficients.obj M) := by
  intro h
  have hh := congrArg
    (fun f : integerCoefficients.obj M ⟶ integerCoefficients.obj M =>
      (f.hom ((1 : ZMod 4), 0)).1) h
  change (2 : ℕ) • (1 : ZMod 4) = 1 at hh
  rw [nsmul_eq_mul, mul_one] at hh
  exact (by decide : (2 : ZMod 4) ≠ 1) hh

private theorem coefficient_square : coefficient.app M ≫ coefficient.app M = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change (2 : ℕ) • ((2 : ℕ) • x.1) = 0
    rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
      show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]
  · change (2 : ℕ) • ((2 : ℕ) • x.2) = 0
    rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
      show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]

/-- **The actual coefficient is nonzero, nonidentity and noninvertible.**
On \(F(M)\), multiplication by two over \(\mathbb Z/4\) is nonzero and
not the identity, while its square is zero. It is not monic and hence not
invertible; this is the coefficient used in both native comparison routes.

Source: derived here. -/
theorem coefficient_nontrivial : coefficient.app M ≠ 0 ∧
    coefficient.app M ≠ 𝟙 (integerCoefficients.obj M) ∧ ¬ Mono (coefficient.app M) := by
  refine ⟨coefficient_ne_zero, coefficient_ne_id, ?_⟩
  intro h
  letI := h
  apply coefficient_ne_zero
  apply (cancel_mono (coefficient.app M)).mp
  rw [coefficient_square, zero_comp]

/-- **Both native source/coefficient routes preserve the normalized splitting.**
For the actual \(K,s\), integer restriction \(F\), source matrix \(A\),
and noninvertible \(\tau=2\cdot1_F\), the two original routes commute
and are compatible with \((F(s))^{\mathrm{norm}}\).

Source: derived here. -/
theorem normalized_matrix_coefficient_square :
    (integerCoefficients.mapHomologicalComplex (ComplexShape.down ℤ)).map (constantMap upper) ≫
        (NatTrans.mapHomologicalComplex coefficient (ComplexShape.down ℤ)).app K =
      (NatTrans.mapHomologicalComplex coefficient (ComplexShape.down ℤ)).app K ≫
        (integerCoefficients.mapHomologicalComplex (ComplexShape.down ℤ)).map
          (constantMap upper) ∧
    HomologicalComplex.Splitting.Compatible (splitting.map integerCoefficients).normalize
      (splitting.map integerCoefficients).normalize
      ((integerCoefficients.mapHomologicalComplex (ComplexShape.down ℤ)).map
        (constantMap upper) ≫
        (NatTrans.mapHomologicalComplex coefficient (ComplexShape.down ℤ)).app K) := by
  exact ⟨NatTrans.mapHomologicalComplex_naturality coefficient (constantMap upper),
    (HomologicalComplex.Splitting.compatible_normalized_interchange
      (constantMap_compatible upper) integerCoefficients integerCoefficients coefficient).1⟩

/-- **The actual image-model coefficient square commutes.** For the original
\(K,s\), native integer restriction \(F\), and nonidentity scalar \(\tau\),
the constructed \(F(I_s)\cong I_{F(s)}\) commutes with both native
coefficient routes, using the original image map rather than a replacement model.

Source: derived here. -/
theorem image_coefficient_square :
    (HomologicalComplex.Splitting.homologyImageCoefficientIso splitting integerCoefficients).hom ≫
        HomologicalComplex.Splitting.homologyImageMap
          (HomologicalComplex.Splitting.compatible_coefficient splitting
            integerCoefficients integerCoefficients coefficient) =
      (NatTrans.mapHomologicalComplex coefficient (ComplexShape.down ℤ)).app
          (HomologicalComplex.Splitting.homologyImageModel splitting) ≫
        (HomologicalComplex.Splitting.homologyImageCoefficientIso splitting
          integerCoefficients).hom :=
  HomologicalComplex.Splitting.homologyImageCoefficientIso_hom_coefficient_naturality
    splitting integerCoefficients integerCoefficients coefficient

/-- **The actual ordinary homology coefficient square commutes.** For \(K,s,F\)
and the original nonidentity \(\tau\), the constructed comparison
\(F(H_2K)\cong H_2(FK)\) commutes with \(\tau_{H_2K}\) and the actual
native homology map \(H_2(\tau_K)\).

Source: derived here. -/
theorem homology_coefficient_square :
    coefficient.app (K.homology 2) ≫
        (HomologicalComplex.Splitting.splitHomologyCoefficientIso
          splitting integerCoefficients 2).hom =
      (HomologicalComplex.Splitting.splitHomologyCoefficientIso
          splitting integerCoefficients 2).hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex coefficient (ComplexShape.down ℤ)).app K) 2 :=
  HomologicalComplex.Splitting.splitHomologyCoefficientIso_coefficient_naturality
    splitting integerCoefficients integerCoefficients coefficient 2

/-- **The reverse ordinary homology coefficient square also commutes.** For
the same actual \(K,s,F,\tau\), the inverse comparison on \(H_2(FK)\)
commutes with the original nonidentity coefficient and native homology map.
The two arrows are the inverses of the constructed image-chart comparisons.

Source: derived here. -/
theorem homology_coefficient_inverse_square :
    homologyMap ((NatTrans.mapHomologicalComplex coefficient (ComplexShape.down ℤ)).app K) 2 ≫
        (HomologicalComplex.Splitting.splitHomologyCoefficientIso
          splitting integerCoefficients 2).inv =
      (HomologicalComplex.Splitting.splitHomologyCoefficientIso
          splitting integerCoefficients 2).inv ≫ coefficient.app (K.homology 2) :=
  HomologicalComplex.Splitting.splitHomologyCoefficientIso_coefficient_inv_naturality
    splitting integerCoefficients integerCoefficients coefficient 2

/-- **The actual mapped ordinary homology coefficient is nonzero.** For the
displayed complex and integer restriction \(F\), \(H_2(\tau_K)\ne0\).
The original \(H_2K\cong M\), its functor image, and the constructed split
homology comparison transfer the scalar-two witness \((1,0)\mapsto(2,0)\).

Source: derived here. -/
theorem mapped_homology_coefficient_ne_zero :
    homologyMap
      ((NatTrans.mapHomologicalComplex coefficient (ComplexShape.down ℤ)).app K) 2 ≠ 0 := by
  intro h
  have hh : coefficient.app (K.homology 2) = 0 := by
    apply (cancel_mono
      (HomologicalComplex.Splitting.splitHomologyCoefficientIso
        splitting integerCoefficients 2).hom).mp
    rw [homology_coefficient_square, h, comp_zero, zero_comp]
  apply coefficient_ne_zero
  apply (cancel_epi (integerCoefficients.map stalkHomologyIso.hom)).mp
  rw [coefficient.naturality stalkHomologyIso.hom, hh, zero_comp, comp_zero]

end MathlibExtTest.NormalizedSplitMatrixCoefficients
