/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleRoosEventuallyEpimorphic
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosCokernelCoherence

/-!
# Coefficient families of eventually epimorphic module towers

The original Roos cokernel vanishes from the actual transition hypothesis.
Every coefficient map between such towers is consequently invertible on that
cokernel. Arbitrary indexed families have a natural zero comparison, allowing
an independent finite cutoff at each family object. A right-exact coefficient
functor preserves the actual transition epis; its canonical Roos comparison is
invertible on these towers without assuming preservation of their products.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

universe u v uJ vJ uS vS

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R]

/-- An arbitrary original tower map is invertible on the earned zero Roos cokernels. -/
theorem moduleRoos_map_isIso {A B : ℕᵒᵖ ⥤ ModuleCat.{v} R} (α : A ⟶ B)
    (NA NB : ℕ)
    (hA : ∀ m : ℕ, NA ≤ m → Epi (A.map (homOfLE (Nat.le_succ m)).op))
    (hB : ∀ m : ℕ, NB ≤ m → Epi (B.map (homOfLE (Nat.le_succ m)).op)) :
    IsIso (sequentialLimOneMap α) := by
  have h₁ := moduleRoos_limOne_isZero_eventually A NA hA
  have h₂ := moduleRoos_limOne_isZero_eventually B NB hB
  let e : sequentialLimOne A ≅ sequentialLimOne B :=
    { hom := sequentialLimOneMap α
      inv := 0
      hom_inv_id := h₁.eq_of_src _ _
      inv_hom_id := h₂.eq_of_src _ _ }
  exact e.isIso_hom

section Families

variable {J : Type uJ} [Category.{vJ} J]

/-- An arbitrary family of epimorphic towers has its actual natural zero cokernel. -/
def moduleRoosFamilyZeroIso (T : J ⥤ (ℕᵒᵖ ⥤ ModuleCat.{v} R))
    (hT : ∀ j : J, ∀ m : ℕ, Epi ((T.obj j).map (homOfLE (Nat.le_succ m)).op)) :
    T ⋙ sequentialLimOneFunctor ≅ (Functor.const J).obj (0 : ModuleCat.{v} R) :=
  NatIso.ofComponents (fun j => (moduleRoos_limOne_isZero (T.obj j) (hT j)).isoZero) (by
    intro j k f
    exact (isZero_zero (ModuleCat.{v} R)).eq_of_tgt _ _)

/-- Each family tower may have its OWN eventual-epi cutoff. -/
def moduleRoosFamilyEventualZeroIso (T : J ⥤ (ℕᵒᵖ ⥤ ModuleCat.{v} R))
    (hT : ∀ j : J, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      Epi ((T.obj j).map (homOfLE (Nat.le_succ m)).op)) :
    T ⋙ sequentialLimOneFunctor ≅ (Functor.const J).obj (0 : ModuleCat.{v} R) :=
  NatIso.ofComponents (fun j =>
    (moduleRoos_limOne_isZero_eventually (T.obj j) (Classical.choose (hT j))
      (Classical.choose_spec (hT j))).isoZero) (by
        intro j k f
        exact (isZero_zero (ModuleCat.{v} R)).eq_of_tgt _ _)

/-- Family coefficient maps become invertible on the original cokernels, with objectwise cuts. -/
theorem moduleRoosFamilyMap_isIso
    {T U : J ⥤ (ℕᵒᵖ ⥤ ModuleCat.{v} R)} (α : T ⟶ U)
    (hT : ∀ j : J, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      Epi ((T.obj j).map (homOfLE (Nat.le_succ m)).op))
    (hU : ∀ j : J, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      Epi ((U.obj j).map (homOfLE (Nat.le_succ m)).op)) :
    IsIso (Functor.whiskerRight α sequentialLimOneFunctor) := by
  letI : ∀ j : J, IsIso ((Functor.whiskerRight α sequentialLimOneFunctor).app j) := fun j => by
    change IsIso (sequentialLimOneMap (α.app j))
    exact moduleRoos_map_isIso (α.app j) (Classical.choose (hT j))
      (Classical.choose (hU j)) (Classical.choose_spec (hT j)) (Classical.choose_spec (hU j))
  infer_instance

end Families

section Coefficients

variable {S : Type uS} [Ring S]
    (H : ModuleCat.{v} R ⥤ ModuleCat.{vS} S) [H.Additive] [PreservesFiniteColimits H]
    (A : ℕᵒᵖ ⥤ ModuleCat.{v} R) (N : ℕ)
    (hA : ∀ m : ℕ, N ≤ m → Epi (A.map (homOfLE (Nat.le_succ m)).op))

include N hA

/-- Right exactness preserves the original eventual transition epis, without product exchange. -/
theorem moduleRoos_mapped_transition_epi (m : ℕ) (hm : N ≤ m) :
    Epi ((A ⋙ H).map (homOfLE (Nat.le_succ m)).op) := by
  let f := A.map (homOfLE (Nat.le_succ m)).op
  haveI : Epi f := hA m hm
  change Epi (H.map f)
  apply Preadditive.epi_of_cokernel_zero
  rw [← PreservesCokernel.π_iso_hom H f, cokernel.π_of_epi,
    H.map_zero, zero_comp]

/-- The actual right-exact comparison is invertible on eventually epic module towers. -/
theorem moduleRoos_cokernelComparison_isIso :
    IsIso (SequentialRoos.cokernelComparison H A) := by
  have h₁ := moduleRoos_limOne_isZero_eventually A N hA
  have h₂ := moduleRoos_limOne_isZero_eventually (A ⋙ H) N
    (moduleRoos_mapped_transition_epi H A N hA)
  have hH : IsZero (H.obj (sequentialLimOne A)) := by
    apply isZero_of_id_eq_zero
    rw [← H.map_id, h₁.eq_of_src (𝟙 _) 0, H.map_zero]
  let e : H.obj (sequentialLimOne A) ≅ sequentialLimOne (A ⋙ H) :=
    { hom := SequentialRoos.cokernelComparison H A
      inv := 0
      hom_inv_id := hH.eq_of_src _ _
      inv_hom_id := h₂.eq_of_src _ _ }
  exact e.isIso_hom

end Coefficients

end CategoryTheory.Limits
