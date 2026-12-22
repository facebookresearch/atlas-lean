/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.NonsingularColimit

/-! # The nondegenerate carrier colimit of the inner two-horn -/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

namespace MathlibExtTest.HornCarrierColimit

abbrev H : SSet.{0} := Λ[2, (1 : Fin 3)]
abbrev inclusion : H ⟶ (Δ[2] : SSet.{0}) := (Λ[2, (1 : Fin 3)]).ι

example : H.Finite := inferInstance
example : H.Nonsingular := inferInstance

private theorem ambient_edge (j : Fin 3) (hj : j ≠ 1) :
    inclusion.app (op ⦋1⦌) (yonedaEquiv (SSet.horn.ι 1 j hj)) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (n := 1) j) := by
  rw [← yonedaEquiv_comp]
  change yonedaEquiv (SSet.horn.ι 1 j hj ≫ _) = _
  rw [SSet.horn.ι_ι]
  exact yonedaEquiv_map (SimplexCategory.δ (n := 1) j)

def edge (j : Fin 3) (hj : j ≠ 1) : H.nonDegenerate 1 :=
  ⟨yonedaEquiv (SSet.horn.ι 1 j hj),
    (SSet.nonDegenerate_iff_of_mono inclusion _).mp (by
      rw [ambient_edge j hj, SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono]
      infer_instance)⟩

abbrev leftEdge : H.nonDegenerate 1 := edge 2 (by decide)
abbrev rightEdge : H.nonDegenerate 1 := edge 0 (by decide)
abbrev left : H.N := SSet.N.mk leftEdge.val leftEdge.property
abbrev right : H.N := SSet.N.mk rightEdge.val rightEdge.property
abbrev middle : H.N := SSet.N.mk (H.δ (0 : Fin 2) leftEdge.val)
  (SSet.nonDegenerate_δ leftEdge.property 0)

private theorem edges_distinct : leftEdge ≠ rightEdge := by
  intro h
  have hm := congrArg (fun v : H.nonDegenerate 1 => inclusion.app (op ⦋1⦌) v.val) h
  change inclusion.app (op ⦋1⦌) (yonedaEquiv (SSet.horn.ι 1 2 (by decide))) =
    inclusion.app (op ⦋1⦌) (yonedaEquiv (SSet.horn.ι 1 0 (by decide))) at hm
  rw [ambient_edge, ambient_edge] at hm
  have he := SSet.stdSimplex.objEquiv.symm.injective hm
  have hv := congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ => f (0 : Fin 2)) he
  exact (by decide : (0 : Fin 3) ≠ 1) hv

/-- The inner two-horn cannot be replaced by any representable simplex. -/
theorem not_representable (n : ℕ) : ¬ Nonempty (H ≅ (Δ[n] : SSet.{0})) := by
  rintro ⟨e⟩
  let bound : (Δ[n] : SSet.{0}).HasDimensionLT 2 :=
    (SSet.hasDimensionLT_iff_of_iso e 2).mp inferInstance
  have hu : n < 2 := (Δ[n] : SSet.{0}).dim_lt_of_nonDegenerate
    ⟨_, SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate n⟩ 2
  let nd := SSet.nonDegenerateEquivOfIso (n := 1) e
  let f := SSet.stdSimplex.objEquiv (nd leftEdge).val
  let mono : Mono f := (SSet.stdSimplex.mem_nonDegenerate_iff_mono _).mp (nd leftEdge).property
  have hl : 1 ≤ n := SimplexCategory.len_le_of_mono f
  have hn : n = 1 := by omega
  subst n
  apply edges_distinct
  apply nd.injective
  apply Subtype.ext
  have top_eq (z : (Δ[1] : SSet.{0}).nonDegenerate 1) :
      z.val = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    obtain ⟨simplex, hs⟩ := z
    exact Set.mem_singleton_iff.mp (SSet.stdSimplex.nonDegenerate_top_dim 1 ▸ hs)
  exact (top_eq (nd leftEdge)).trans (top_eq (nd rightEdge)).symm

theorem shared : H.δ (0 : Fin 2) leftEdge.val = H.δ (1 : Fin 2) rightEdge.val := by
  have h := congrArg (fun g : (Δ[0] : SSet.{0}) ⟶ H => yonedaEquiv g)
    SSet.horn₂₁.isPushout.{0}.w
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
  exact h

theorem ordinal_coface_mono (i : Fin 2) : Mono (SimplexCategory.δ (n := 0) i) := by
  exact SimplexCategory.mono_iff_injective.mpr Fin.succAbove_right_injective

abbrev middleLeft : middle ≤ left :=
  SSet.N.le_iff_exists_mono.mpr
    ⟨SimplexCategory.δ (n := 0) (0 : Fin 2), ordinal_coface_mono 0, rfl⟩

abbrev middleRight : middle ≤ right :=
  SSet.N.le_iff_exists_mono.mpr
    ⟨SimplexCategory.δ (n := 0) (1 : Fin 2), ordinal_coface_mono 1, shared.symm⟩

/-- The joint is the right endpoint of the left piece and the left endpoint of the right piece. -/
theorem transition_maps :
    H.functorN'.map (homOfLE middleLeft) = SSet.stdSimplex.δ (0 : Fin 2) ∧
    H.functorN'.map (homOfLE middleRight) = SSet.stdSimplex.δ (1 : Fin 2) := by
  have hl := (@SSet.N.monoOfLE_eq_iff H _ middle left middleLeft
    (SimplexCategory.δ (n := 0) (0 : Fin 2)) (ordinal_coface_mono 0)).mpr rfl
  have hr := (@SSet.N.monoOfLE_eq_iff H _ middle right middleRight
    (SimplexCategory.δ (n := 0) (1 : Fin 2)) (ordinal_coface_mono 1)).mpr shared.symm
  have leftMono : Mono (SSet.N.monoOfLE middleLeft) := hl.symm ▸ ordinal_coface_mono 0
  have rightMono : Mono (SSet.N.monoOfLE middleRight) := hr.symm ▸ ordinal_coface_mono 1
  change SSet.stdSimplex.map (SemiSimplexCategory.toSimplexCategory.map
      (@SemiSimplexCategory.homOfMono _ _ (SSet.N.monoOfLE middleLeft) leftMono)) = _ ∧
    SSet.stdSimplex.map (SemiSimplexCategory.toSimplexCategory.map
      (@SemiSimplexCategory.homOfMono _ _ (SSet.N.monoOfLE middleRight) rightMono)) = _
  refine ⟨?_, ?_⟩
  · exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => SSet.stdSimplex.{0}.map f)
      ((@SemiSimplexCategory.toSimplexCategory_map_homOfMono
        ⦋0⦌ₛ ⦋1⦌ₛ (SSet.N.monoOfLE middleLeft) leftMono).trans hl)
  · exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => SSet.stdSimplex.{0}.map f)
      ((@SemiSimplexCategory.toSimplexCategory_map_homOfMono
        ⦋0⦌ₛ ⦋1⦌ₛ (SSet.N.monoOfLE middleRight) rightMono).trans hr)

/-- Read back the two actual edge legs of the carrier cocone. -/
theorem canonical_legs :
    H.coconeN'.ι.app left = SSet.horn₂₁.ι₀₁ ∧ H.coconeN'.ι.app right = SSet.horn₂₁.ι₁₂ :=
  ⟨SSet.yonedaEquiv.symm_apply_apply _, SSet.yonedaEquiv.symm_apply_apply _⟩

/-- Collapse `01` to vertex zero and keep `12` as the whole target edge. -/
def collapse : H ⟶ (Δ[1] : SSet.{0}) := inclusion ≫ SSet.stdSimplex.σ (0 : Fin 2)

noncomputable def collapseCone : Cocone H.functorN' := H.coconeN'.extend collapse

noncomputable def glued : H ⟶ (Δ[1] : SSet.{0}) := H.isColimitCoconeN'.desc collapseCone

/-- The stock carrier colimit descender has different values on the two actual edges. -/
theorem glued_legs :
    SSet.horn₂₁.ι₀₁ ≫ glued = SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) ∧
    SSet.horn₂₁.ι₁₂ ≫ glued = 𝟙 (Δ[1] : SSet.{0}) := by
  have hl := H.isColimitCoconeN'.fac collapseCone left
  have hr := H.isColimitCoconeN'.fac collapseCone right
  change H.coconeN'.ι.app left ≫ glued = H.coconeN'.ι.app left ≫ collapse at hl
  change H.coconeN'.ι.app right ≫ glued = H.coconeN'.ι.app right ≫ collapse at hr
  rw [canonical_legs.1] at hl
  rw [canonical_legs.2] at hr
  have hleft : SSet.horn₂₁.ι₀₁ ≫ inclusion = SSet.stdSimplex.δ (2 : Fin 3) :=
    SSet.horn.ι_ι (n := 1) 1 2 (by decide)
  have hright : SSet.horn₂₁.ι₁₂ ≫ inclusion = SSet.stdSimplex.δ (0 : Fin 3) :=
    SSet.horn.ι_ι (n := 1) 1 0 (by decide)
  have collapse_leg (leg : (Δ[1] : SSet.{0}) ⟶ H) (i : Fin 3)
      (he : leg ≫ inclusion = SSet.stdSimplex.δ i) :
      leg ≫ collapse = SSet.stdSimplex.δ i ≫ SSet.stdSimplex.σ (0 : Fin 2) :=
    (Category.assoc leg inclusion (SSet.stdSimplex.σ (0 : Fin 2))).symm.trans
      (congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Δ[2] =>
        f ≫ SSet.stdSimplex.σ (0 : Fin 2)) he)
  refine ⟨hl.trans (collapse_leg _ 2 hleft), hr.trans ((collapse_leg _ 0 hright).trans ?_)⟩
  change SSet.stdSimplex.map (SimplexCategory.δ (n := 1) (0 : Fin 3)) ≫
    SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
  rw [← SSet.stdSimplex.map_comp,
    SimplexCategory.δ_comp_σ_self' (show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl)]
  exact CategoryTheory.Functor.map_id (SSet.stdSimplex.{0}) ⦋1⦌

end MathlibExtTest.HornCarrierColimit
