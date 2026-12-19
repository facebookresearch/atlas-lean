/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Homological.FiniteCyclic
public import Mathlib.Data.ZMod.Basic

/-!
# Group-ring coordinates of the native finite cyclic resolution

The native periodic projective resolution is used without a field or
characteristic hypothesis. Its exactness comes from group-ring coordinates:
the norm has constant coefficients equal to augmentation, its kernel is the
augmentation kernel, and generator-invariant coefficients are constant.
The positive-order cyclic group is instantiated by its actual modular generator.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Finsupp
open scoped MonoidAlgebra

namespace Rep.FiniteCyclicGroup

variable (k : Type u) {G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- The ordinary generator difference on the actual group ring. -/
abbrev regularDifference (g : G) : k[G] →ₗ[k] k[G] :=
  Representation.leftRegular k G g - LinearMap.id

/-- The ordinary norm on the actual group ring. -/
abbrev regularNorm : k[G] →ₗ[k] k[G] := (Representation.leftRegular k G).norm

/-- The sum of the actual group-ring coefficients. -/
def regularAugmentation : k[G] →ₗ[k] k :=
  (Finsupp.linearCombination k (fun _ : G => (1 : k))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp]
lemma regularAugmentation_single (h : G) (a : k) :
    regularAugmentation k (.single h a) = a := by
  simp [regularAugmentation]

/-- Every coefficient of the norm is the actual augmentation. -/
lemma regularNorm_coeff (x : k[G]) (h : G) :
    (regularNorm k x).coeff h = regularAugmentation k x := by
  have e := congrArg (fun f : k[G] →ₗ[k] k[G] => (f x).coeff h)
    (Representation.leftRegular_norm_apply (k := k) (G := G))
  simpa [regularNorm, regularAugmentation, Representation.norm] using e

/-- Norm-zero is exactly the sum-zero coordinate equation. -/
lemma regularNorm_eq_zero_iff (x : k[G]) :
    regularNorm k x = 0 ↔ regularAugmentation k x = 0 := by
  simpa only [regularNorm, regularAugmentation, LinearMap.comp_apply] using
    Representation.leftRegular_norm_eq_zero_iff x

/-- Generator invariance forces all group-ring coefficients to be equal. -/
lemma regularDifference_eq_zero_coeff (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
    (x : k[G]) (hx : regularDifference k g x = 0) (h : G) :
    x.coeff h = x.coeff g := by
  have hfix : Representation.leftRegular k G g x = x := by
    simpa only [regularDifference, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero] using hx
  exact Representation.coeff_of_leftRegular_of_generator g hg x hfix h

/-- The native coordinate proof gives norm-image equal to the difference kernel. -/
lemma regularNorm_range_eq_difference_ker (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    (regularNorm k).range = (regularDifference k g).ker := by
  simpa [regularNorm, regularDifference, Rep.norm, Rep.applyAsHom, Rep.sub_hom] using
    leftRegular.range_norm_eq_ker_applyAsHom_sub k g hg

/-- The native augmentation-coordinate proof gives difference-image equal to the norm kernel. -/
lemma regularDifference_range_eq_norm_ker (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    (regularDifference k g).range = (regularNorm k).ker := by
  simpa [regularNorm, regularDifference, Rep.norm, Rep.applyAsHom, Rep.sub_hom] using
    leftRegular.range_applyAsHom_sub_eq_ker_norm k g hg

/-- The same difference-image is the actual augmentation kernel. -/
lemma regularDifference_range_eq_augmentation_ker (g : G)
    (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    (regularDifference k g).range = (regularAugmentation k).ker := by
  simpa [regularDifference, regularAugmentation, Rep.applyAsHom, Rep.sub_hom] using
    leftRegular.range_applyAsHom_sub_eq_ker_linearCombination k g hg

lemma regularDifferenceNorm_exact (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    Function.Exact (regularDifference k g) (regularNorm k) :=
  LinearMap.exact_iff.mpr (regularDifference_range_eq_norm_ker k g hg)

lemma regularNormDifference_exact (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    Function.Exact (regularNorm k) (regularDifference k g) :=
  LinearMap.exact_iff.mpr (regularNorm_range_eq_difference_ker k g hg)

lemma regularAugmentation_surjective : Function.Surjective (regularAugmentation k (G := G)) := by
  intro a
  exact ⟨.single 1 a, regularAugmentation_single k 1 a⟩

/-- The original augmentation is a categorical cokernel of the original generator difference. -/
def regularAugmentationCofork (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    CokernelCofork (ModuleCat.ofHom (regularDifference k g)) :=
  CokernelCofork.ofπ (ModuleCat.ofHom (regularAugmentation k)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (LinearMap.exact_iff.mpr
      (regularDifference_range_eq_augmentation_ker k g hg)).apply_apply_eq_zero x)

def regularAugmentationIsColimit (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    IsColimit (regularAugmentationCofork k g hg) :=
  ModuleCat.isColimitCokernelCofork _ _
    (LinearMap.exact_iff.mpr (regularDifference_range_eq_augmentation_ker k g hg))
    (regularAugmentation_surjective k)

/-- The native categorical quotient reads the actual coefficient sum. -/
def regularAugmentationCokernelIso (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    cokernel (ModuleCat.ofHom (regularDifference k g)) ≅ ModuleCat.of k k :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (regularAugmentationIsColimit k g hg)

@[reassoc]
lemma regularAugmentationCokernelIso_π (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    cokernel.π (ModuleCat.ofHom (regularDifference k g)) ≫
        (regularAugmentationCokernelIso k g hg).hom = ModuleCat.ofHom (regularAugmentation k) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel _) (regularAugmentationIsColimit k g hg) WalkingParallelPair.one

/-- Every term of the native cyclic resolution is the actual left regular representation. -/
lemma resolution_X (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) (i : ℕ) :
    (resolution k g hg).complex.X i = leftRegular k G := rfl

/-- The projectivity is supplied by the native free group-ring representation. -/
lemma resolution_degree_projective (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) (i : ℕ) :
    Projective ((resolution k g hg).complex.X i) := (resolution k g hg).projective i

/-- All positive-degree exactness is earned by the native coordinate resolution. -/
lemma resolution_exactAt_positive (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) (i : ℕ) :
    (resolution k g hg).complex.ExactAt (i + 1) :=
  (resolution k g hg).complex_exactAt_succ i

end Rep.FiniteCyclicGroup

namespace Rep.FiniteCyclicGroup.PositiveOrder

/-- The actual finite cyclic group of positive modular order. -/
abbrev Group (n : ℕ) := Multiplicative (ZMod n)

def generator (n : ℕ) : Group n := Multiplicative.ofAdd (1 : ZMod n)

lemma generator_orderOf (n : ℕ) : orderOf (generator n) = n := by
  simpa only [generator, orderOf_ofAdd_eq_addOrderOf] using ZMod.addOrderOf_one n

lemma generator_pow_order (n : ℕ) : generator n ^ n = 1 := by
  rw [← generator_orderOf n]
  exact pow_orderOf_eq_one _

/-- Every actual modular coefficient exponent supplies a power of the generator. -/
lemma generator_generates (n : ℕ) : ∀ x : Group n, x ∈ Subgroup.zpowers (generator n) := by
  intro x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x.toAdd
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨a, ?_⟩
  change Multiplicative.ofAdd (1 : ZMod n) ^ a = x
  rw [← Multiplicative.ofAdd_zsmul]
  simpa only [zsmul_eq_mul, mul_one] using congrArg Multiplicative.ofAdd ha

lemma group_card (n : ℕ) [NeZero n] : Fintype.card (Group n) = n := by
  change Fintype.card (ZMod n) = n
  exact ZMod.card n

/-- The existing native projective resolution instantiated at an arbitrary positive order. -/
abbrev projectiveResolution (k : Type u) [CommRing k] (n : ℕ) [NeZero n] :
    ProjectiveResolution (Rep.trivial k (Group n) k) :=
  Rep.FiniteCyclicGroup.resolution k (generator n) (generator_generates n)

lemma projectiveResolution_exactAt (k : Type u) [CommRing k]
    (n : ℕ) [NeZero n] (i : ℕ) :
    (projectiveResolution k n).complex.ExactAt (i + 1) :=
  (projectiveResolution k n).complex_exactAt_succ i

end Rep.FiniteCyclicGroup.PositiveOrder
