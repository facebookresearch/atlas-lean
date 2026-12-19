/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ZModCoextensionRationalCircle
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# First-derived coextension to a square quotient

For `n > 0`, the integer module `ℤ/n` has the injective resolution
`ℤ/n → ℚ/ℤ --n→ ℚ/ℤ`, where the augmentation sends `a` to `a/n`.
Coextension along `ℤ → ℤ/(n²)` identifies both rational-circle terms
with the regular `ℤ/(n²)`-module and the differential with multiplication
by `n`.

Reduction `ℤ/(n²) → ℤ/n` is the cokernel of that multiplication map.
The injective-resolution comparison and the homology/opcycle maps give
`R¹coextension(ℤ/n) ≅ ℤ/n` as `ℤ/(n²)`-modules, with the residue action
defined by reduction. The cokernel comparison preserves the reduction
projection. In particular this construction applies for every `n ≥ 2`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ModuleCat.ZModCoextension

abbrev SquareCategory (n : ℕ) := QuotientCategory (n * n)
abbrev squareCoextension (n : ℕ) : IntegerCategory ⥤ SquareCategory n := coextension (n * n)
abbrev coefficient (n : ℕ) : IntegerCategory := ModuleCat.of ℤ (ZMod n)

/-- The reduction homomorphism `ℤ/(n²) → ℤ/n`. -/
def squareReduction (n : ℕ) : ZMod (n * n) →+* ZMod n :=
  ZMod.castHom (dvd_mul_right n n) (ZMod n)

abbrev residue (n : ℕ) : SquareCategory n :=
  (ModuleCat.restrictScalars (squareReduction n)).obj (ModuleCat.of (ZMod n) (ZMod n))

def squareReductionMap (n : ℕ) : regular (n * n) ⟶ residue n := ModuleCat.ofHom
  { toFun := squareReduction n
    map_add' := (squareReduction n).map_add
    map_smul' := by
      intro s x
      change squareReduction n (s * x) = squareReduction n s * squareReduction n x
      exact (squareReduction n).map_mul s x }

theorem squareScalar_reduction (n : ℕ) :
    regularScalar (n * n) (n : ℤ) ≫ squareReductionMap n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change squareReduction n (((n : ℤ) : ZMod (n * n)) * x) = 0
  rw [map_mul, map_intCast, Int.cast_natCast, ZMod.natCast_self, zero_mul]

def squareReductionSequence (n : ℕ) : ShortComplex (SquareCategory n) :=
  ShortComplex.mk (regularScalar (n * n) (n : ℤ)) (squareReductionMap n)
    (squareScalar_reduction n)

/-- Kernel membership of reduction `ℤ/(n²) → ℤ/n` supplies a preimage under multiplication by
`n`. -/
theorem squareReductionSequence_exact (n : ℕ) : (squareReductionSequence n).Exact := by
  apply (ShortComplex.moduleCat_exact_iff (squareReductionSequence n)).2
  intro x hx
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have hz : (z : ZMod n) = 0 := by
    simpa only [squareReductionSequence, squareReductionMap, map_intCast] using hx
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z n).1 hz
  refine ⟨(a : ZMod (n * n)), ?_⟩
  change ((n : ℤ) : ZMod (n * n)) * (a : ZMod (n * n)) = (z : ZMod (n * n))
  rw [← Int.cast_mul, ha]

instance squareReductionMap_epi (n : ℕ) : Epi (squareReductionMap n) :=
  (ModuleCat.epi_iff_surjective _).2 (ZMod.castHom_surjective (dvd_mul_right n n))

def squareCokernelHom (n : ℕ) : cokernel (regularScalar (n * n) (n : ℤ)) ⟶ residue n :=
  cokernel.desc _ (squareReductionMap n) (squareScalar_reduction n)

instance squareCokernelHom_mono (n : ℕ) : Mono (squareCokernelHom n) :=
  (squareReductionSequence_exact n).mono_cokernelDesc

instance squareCokernelHom_epi (n : ℕ) : Epi (squareCokernelHom n) := by
  letI : Epi (cokernel.π (regularScalar (n * n) (n : ℤ)) ≫ squareCokernelHom n) := by
    change Epi (cokernel.π _ ≫ cokernel.desc _ (squareReductionMap n) (squareScalar_reduction n))
    rw [cokernel.π_desc]
    infer_instance
  exact epi_of_epi (cokernel.π _) (squareCokernelHom n)

/-- The cokernel of multiplication by `n` on `ℤ/(n²)` is `ℤ/n`, with its reduction-module
action. -/
def squareCokernelIso (n : ℕ) : cokernel (regularScalar (n * n) (n : ℤ)) ≅ residue n :=
  haveI : IsIso (squareCokernelHom n) := isIso_of_mono_of_epi _
  asIso (squareCokernelHom n)

@[reassoc (attr := simp)]
theorem squareCokernelIso_π (n : ℕ) :
    cokernel.π (regularScalar (n * n) (n : ℤ)) ≫ (squareCokernelIso n).hom = squareReductionMap n :=
  cokernel.π_desc _ _ _

/-- The integer-linear fraction augmentation `ℤ/n → ℚ/ℤ`, `a ↦ a/n`. -/
def rationalAugmentation (n : ℕ) : coefficient n ⟶ rationalCircle :=
  ModuleCat.ofHom (character n).toIntLinearMap

theorem rationalAugmentation_scalar (n : ℕ) :
    rationalAugmentation n ≫ rationalScalar (n : ℤ) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (n : ℤ) • character n a = 0
  rw [← (character n).map_zsmul]
  have ha : (n : ℤ) • a = 0 := by
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  rw [ha, map_zero]

def rationalSequence (n : ℕ) : ShortComplex IntegerCategory :=
  ShortComplex.mk (rationalAugmentation n) (rationalScalar (n : ℤ)) (rationalAugmentation_scalar n)

/-- For `n > 0`, the fraction map `ℤ/n → ℚ/ℤ` is the kernel of the surjective multiplication-
by-`n` map. -/
theorem rationalSequence_shortExact (n : ℕ) (hn : 0 < n) : (rationalSequence n).ShortExact := by
  letI : Mono (rationalAugmentation n) := (ModuleCat.mono_iff_injective _).2
    (character_injective n hn)
  letI : Epi (rationalScalar (n : ℤ)) := (ModuleCat.epi_iff_surjective _).2
    (DivisibleBy.surjective_smul (A := RationalCircle) (α := ℤ)
      (Nat.cast_ne_zero.mpr hn.ne' : (n : ℤ) ≠ 0))
  refine { exact := (ShortComplex.moduleCat_exact_iff (rationalSequence n)).2 ?_ }
  intro x hx
  change (n : ℤ) • x = 0 at hx
  exact character_surjective_on_torsion n hn x (by simpa using hx)

def resolutionTerm : ℕ → IntegerCategory
  | 0 => rationalCircle
  | 1 => rationalCircle
  | _ + 2 => 0

def resolutionDifferential (n : ℕ) : ∀ j : ℕ, resolutionTerm j ⟶ resolutionTerm (j + 1)
  | 0 => rationalScalar (n : ℤ)
  | 1 => 0
  | _ + 2 => 0

theorem resolutionDifferential_squared (n j : ℕ) :
    resolutionDifferential n j ≫ resolutionDifferential n (j + 1) = 0 := by
  cases j with
  | zero => exact comp_zero _
  | succ j =>
      cases j with
      | zero => exact zero_comp _
      | succ j => exact zero_comp _

/-- The two-term rational-circle complex in degrees zero and one, with multiplication by `n` as
its differential. -/
def rationalCocomplex (n : ℕ) : CochainComplex IntegerCategory ℕ :=
  CochainComplex.of resolutionTerm (resolutionDifferential n) (resolutionDifferential_squared n)

@[simp]
theorem rationalCocomplex_d_zero_one (n : ℕ) :
    (rationalCocomplex n).d 0 1 = rationalScalar (n : ℤ) := by
  simp [rationalCocomplex, resolutionDifferential]

@[simp]
theorem rationalCocomplex_d_succ (n j : ℕ) : (rationalCocomplex n).d (j + 1) (j + 2) = 0 := by
  cases j <;> simp [rationalCocomplex, resolutionDifferential]

theorem rationalCocomplex_injective (n j : ℕ) : Injective ((rationalCocomplex n).X j) := by
  cases j with
  | zero => change Injective rationalCircle; infer_instance
  | succ j =>
      cases j with
      | zero => change Injective rationalCircle; infer_instance
      | succ j =>
          apply IsZero.injective
          change IsZero (0 : IntegerCategory)
          exact isZero_zero IntegerCategory

theorem rationalCocomplex_exactAt_succ (n : ℕ) (hn : 0 < n) (j : ℕ) :
    (rationalCocomplex n).ExactAt (j + 1) := by
  cases j with
  | zero =>
      rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
      let J : ShortComplex IntegerCategory :=
        ShortComplex.mk (rationalScalar (n : ℤ)) (0 : rationalCircle ⟶ 0) (comp_zero _)
      letI : Epi (rationalScalar (n : ℤ)) := (rationalSequence_shortExact n hn).epi_g
      have hJ : J.Exact := (J.exact_iff_epi rfl).2 inferInstance
      simpa only [J, rationalCocomplex, HomologicalComplex.sc',
        HomologicalComplex.shortComplexFunctor', CochainComplex.of_d,
        resolutionTerm, resolutionDifferential] using hJ
  | succ j =>
      apply HomologicalComplex.ExactAt.of_isZero
      change IsZero (0 : IntegerCategory)
      exact isZero_zero IntegerCategory

def rationalAugmentationMap (n : ℕ) :
    (CochainComplex.single₀ IntegerCategory).obj (coefficient n) ⟶ rationalCocomplex n :=
  (CochainComplex.fromSingle₀Equiv (rationalCocomplex n) (coefficient n)).symm
    ⟨rationalAugmentation n, by
      rw [rationalCocomplex_d_zero_one]
      exact rationalAugmentation_scalar n⟩

@[simp]
theorem rationalAugmentationMap_f_zero (n : ℕ) :
    (rationalAugmentationMap n).f 0 = rationalAugmentation n := by simp [rationalAugmentationMap]

/-- For `n > 0`, the fraction augmentation from the degree-zero integer module `ℤ/n` is a quasi-
isomorphism. -/
theorem rationalAugmentationMap_quasiIso (n : ℕ) (hn : 0 < n) :
    QuasiIso (rationalAugmentationMap n) := by
  refine ⟨fun j => ?_⟩
  cases j with
  | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨(rationalSequence_shortExact n hn).exact, (rationalSequence_shortExact n hn).mono_f⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [rationalSequence, rationalAugmentationMap])
          (by simp [rationalSequence])
      all_goals rfl
  | succ j =>
      rw [quasiIsoAt_iff_exactAt]
      · exact rationalCocomplex_exactAt_succ n hn j
      · exact CochainComplex.exactAt_succ_single_obj (coefficient n) j

/-- For `n > 0`, the fraction augmentation and two rational-circle terms with differential `n`
form an injective resolution of `ℤ/n`. -/
def rationalInjectiveResolution (n : ℕ) (hn : 0 < n) : InjectiveResolution (coefficient n) where
  cocomplex := rationalCocomplex n
  injective := rationalCocomplex_injective n
  ι := rationalAugmentationMap n
  quasiIso := rationalAugmentationMap_quasiIso n hn

abbrev squareCoextendedCocomplex (n : ℕ) : CochainComplex (SquareCategory n) ℕ :=
  ((squareCoextension n).mapHomologicalComplex (.up ℕ)).obj (rationalCocomplex n)

def squareCoextendedDegreeOne (n : ℕ) : ShortComplex (SquareCategory n) :=
  ShortComplex.mk ((squareCoextension n).map (rationalScalar (n : ℤ)))
    (0 : (squareCoextension n).obj rationalCircle ⟶ (squareCoextension n).obj (0 : IntegerCategory))
    (comp_zero _)

def squareCoextendedDegreeOneIso (n : ℕ) :
    (squareCoextendedCocomplex n).sc' 0 1 2 ≅ squareCoextendedDegreeOne n :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [squareCoextendedCocomplex, squareCoextendedDegreeOne])
    (by simp [squareCoextendedCocomplex, squareCoextendedDegreeOne])

/-- For `n > 0`, the coextended rational-circle term comparison identifies the cokernel
differential with multiplication by `n` on `ℤ/(n²)`. -/
def squareCoextensionCokernelIso (n : ℕ) (hn : 0 < n) :
    cokernel ((squareCoextension n).map (rationalScalar (n : ℤ))) ≅
      cokernel (regularScalar (n * n) (n : ℤ)) :=
  cokernel.mapIso _ _ (termIso (n * n) (Nat.mul_pos hn hn))
    (termIso (n * n) (Nat.mul_pos hn hn))
    (termIso_integerScalar (n * n) (Nat.mul_pos hn hn) (n : ℤ))

def squareCoextendedHomologyOneIso (n : ℕ) (hn : 0 < n) :
    (squareCoextendedCocomplex n).homology 1 ≅ residue n :=
  (squareCoextendedCocomplex n).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (squareCoextendedDegreeOneIso n) ≪≫
      (squareCoextendedDegreeOne n).asIsoHomologyι rfl ≪≫
        (squareCoextendedDegreeOne n).opcyclesIsoCokernel ≪≫
          squareCoextensionCokernelIso n hn ≪≫ squareCokernelIso n

/-- For `n > 0`, the integer-to-square-quotient coextension has first-derived value `ℤ/n`, with
its reduction-module action. -/
def rightDerivedOneSquareIso (n : ℕ) (hn : 0 < n) :
    ((squareCoextension n).rightDerived 1).obj (coefficient n) ≅ residue n :=
  (rationalInjectiveResolution n hn).isoRightDerivedObj (squareCoextension n) 1 ≪≫
    squareCoextendedHomologyOneIso n hn

end ModuleCat.ZModCoextension
