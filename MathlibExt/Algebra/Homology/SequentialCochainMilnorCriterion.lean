/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorNaturality
public import MathlibExt.Algebra.Homology.SequentialCochainMilnorModels
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialConstantImage
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# A constant-image criterion for the actual cochain limit lift

The cochain bonding maps have chosen degreewise sections. If the
coaugmentation maps on homology are monic and every homology bonding map
has image in the preceding coaugmentation image, the constant-image
construction proves both the homology lim¹ vanishing and the homology
limit-cone property. The native Milnor sequence therefore proves that the
original cochain limit lift is a quasi-isomorphism.

The comparison and vanishing are conclusions. No term bound, supplied
homology isomorphism, or spectral-sequence convergence is a premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  {K : CochainComplex C ℤ} {T : ℕᵒᵖ ⥤ CochainComplex C ℤ} [HasLimit T]
  (α : (Functor.const ℕᵒᵖ).obj K ⟶ T)

local instance sequentialMilnorCriterionHasLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- The original coaugmentation induces its actual constant homology coaugmentation. -/
def sequentialCochainHomologyCoaugmentation (i : ℤ) :
    (Functor.const ℕᵒᵖ).obj (K.homology i) ⟶ sequentialCochainHomologyTower T i where
  app n := homologyMap (α.app n) i
  naturality {n m} f := by
    have h := congrArg (fun k => homologyMap k i) (α.naturality f)
    simpa only [Functor.const_obj_map, Category.id_comp, homologyMap_comp,
      Functor.comp_map] using h

/-- The constant homology coaugmentation retains its original components. -/
@[simp]
theorem sequentialCochainHomologyCoaugmentation_app (i : ℤ) (n : ℕ) :
    (sequentialCochainHomologyCoaugmentation α i).app (op n) =
      homologyMap (α.app (op n)) i := rfl

variable
  (s : ∀ (n : ℕ) (i : ℤ), (T.obj (op n)).X i ⟶ (T.obj (op (n + 1))).X i)
  (hs : ∀ (n : ℕ) (i : ℤ),
    s n i ≫ (T.map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _)
  (hMono : ∀ (i : ℤ) (n : ℕ), Mono (homologyMap (α.app (op n)) i))
  (hZero : ∀ (i : ℤ) (n : ℕ),
    homologyMap (T.map (homOfLE (Nat.le_succ n)).op) i ≫
      cokernel.π (homologyMap (α.app (op n)) i) = 0)

/-- The original homology-image condition earns lim¹ vanishing. -/
theorem sequentialCochainHomologyLimOne_isZero (i : ℤ) :
    IsZero (sequentialLimOne (sequentialCochainHomologyTower T i)) :=
  isZero_sequentialLimOne_of_constantImage
    (sequentialCochainHomologyCoaugmentation α i) (hMono i) (hZero i)

/-- The same original image condition earns the actual homology limit cone. -/
def sequentialCochainHomologyCoaugmentationIsLimit (i : ℤ) :
    IsLimit (Cone.mk (K.homology i) (sequentialCochainHomologyCoaugmentation α i)) :=
  isLimit_of_constantImage
    (sequentialCochainHomologyCoaugmentation α i) (hMono i) (hZero i)

/-- The actual cochain limit lift followed by the last Milnor map is
the original homology limit lift, as checked on every original leg. -/
theorem sequentialCochainLimitLift_comp_milnor (i : ℤ) :
    homologyMap (limit.lift T (Cone.mk K α)) i ≫
        (sequentialCochainMilnor T s hs i).g =
      limit.lift (sequentialCochainHomologyTower T i)
        (Cone.mk (K.homology i) (sequentialCochainHomologyCoaugmentation α i)) := by
  apply limit.hom_ext
  rintro ⟨n⟩
  simp only [Category.assoc, sequentialCochainMilnor_g_π,
    ← homologyMap_comp, limit.lift_π, sequentialCochainHomologyCoaugmentation]

/-- The native homology limit lift is an isomorphism, derived from its
earned original limiting cone. -/
theorem sequentialCochainHomologyLimitLift_isIso (i : ℤ) :
    IsIso (limit.lift (sequentialCochainHomologyTower T i)
      (Cone.mk (K.homology i) (sequentialCochainHomologyCoaugmentation α i))) := by
  let hc := sequentialCochainHomologyCoaugmentationIsLimit α hMono hZero i
  let e := hc.conePointUniqueUpToIso (limit.isLimit (sequentialCochainHomologyTower T i))
  have he : e.hom = limit.lift (sequentialCochainHomologyTower T i)
      (Cone.mk (K.homology i) (sequentialCochainHomologyCoaugmentation α i)) := by
    apply limit.hom_ext
    intro n
    exact (IsLimit.conePointUniqueUpToIso_hom_comp hc
      (limit.isLimit (sequentialCochainHomologyTower T i)) n).trans
        (limit.lift_π _ _ n).symm
  rw [← he]
  infer_instance

/-- The native Milnor sequence makes the original cochain limit lift
an isomorphism on actual homology in every degree. -/
theorem sequentialCochainLimitLift_homology_isIso (i : ℤ) :
    IsIso (homologyMap (limit.lift T (Cone.mk K α)) i) := by
  let S := sequentialCochainMilnor T s hs i
  letI : IsIso S.g :=
    (sequentialCochainMilnor_shortExact T s hs i).isIso_g_iff.2
      (sequentialCochainHomologyLimOne_isZero α hMono hZero (i - 1))
  letI := sequentialCochainHomologyLimitLift_isIso α hMono hZero i
  have he : homologyMap (limit.lift T (Cone.mk K α)) i =
      limit.lift (sequentialCochainHomologyTower T i)
        (Cone.mk (K.homology i) (sequentialCochainHomologyCoaugmentation α i)) ≫
          inv S.g := by
    apply (cancel_mono S.g).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact sequentialCochainLimitLift_comp_milnor α s hs i
  rw [he]
  infer_instance

/-- The actual original cochain limit lift is a quasi-isomorphism,
with all comparison and lim¹ claims earned from the original image data. -/
theorem sequentialCochainLimitLift_quasiIso_of_constantImage :
    QuasiIso (limit.lift T (Cone.mk K α)) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact sequentialCochainLimitLift_homology_isIso α s hs hMono hZero i

section OriginalCone

variable (c : Cone T) (hc : IsLimit c) (u : K ⟶ c.pt)

/-- The original coaugmentation followed by the earned original-limit
comparison is precisely the native chosen limit lift of its original legs. -/
theorem sequentialCochainOriginalCoaugmentation_limitLift :
    limit.lift T (c.extend u) =
      u ≫ (sequentialCochainOriginalLimitIso T c hc).hom := by
  apply limit.hom_ext
  intro j
  calc
    limit.lift T (c.extend u) ≫ limit.π T j = (c.extend u).π.app j :=
      limit.lift_π T (c.extend u) j
    _ = u ≫ c.π.app j := rfl
    _ = (u ≫ (sequentialCochainOriginalLimitIso T c hc).hom) ≫ limit.π T j := by
      rw [Category.assoc]
      exact congrArg (fun f => u ≫ f)
        (IsLimit.conePointUniqueUpToIso_hom_comp hc (limit.isLimit T) j).symm

/-- The original coaugmentation is a quasi-isomorphism when its
original homology legs satisfy the constant-image criterion. All
comparisons and vanishings are earned; the original total is retained. -/
theorem sequentialCochainOriginalCoaugmentation_quasiIso_of_constantImage
    (hMonoOriginal : ∀ (i : ℤ) (k : ℕ),
      Mono (homologyMap (u ≫ c.π.app (op k)) i))
    (hZeroOriginal : ∀ (i : ℤ) (k : ℕ),
      homologyMap (T.map (homOfLE (Nat.le_succ k)).op) i ≫
        cokernel.π (homologyMap (u ≫ c.π.app (op k)) i) = 0) :
    QuasiIso u := by
  let β := (c.extend u).π
  have hM : ∀ (i : ℤ) (k : ℕ), Mono (homologyMap (β.app (op k)) i) := by
    intro i k
    exact hMonoOriginal i k
  have hZ : ∀ (i : ℤ) (k : ℕ),
      homologyMap (T.map (homOfLE (Nat.le_succ k)).op) i ≫
        cokernel.π (homologyMap (β.app (op k)) i) = 0 := by
    intro i k
    exact hZeroOriginal i k
  letI : QuasiIso (limit.lift T (c.extend u)) :=
    sequentialCochainLimitLift_quasiIso_of_constantImage β s hs hM hZ
  letI : QuasiIso (u ≫ (sequentialCochainOriginalLimitIso T c hc).hom) := by
    rw [← sequentialCochainOriginalCoaugmentation_limitLift (T := T) c hc u]
    infer_instance
  exact quasiIso_of_comp_right u (sequentialCochainOriginalLimitIso T c hc).hom

end OriginalCone

end HomologicalComplex
