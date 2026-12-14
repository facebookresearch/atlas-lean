/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
public import Mathlib.CategoryTheory.Galois.Topology

/-!
# Automorphisms of a functor to finite sets

For a functor `F : C ⥤ FintypeCat`, whiskering with the inclusion `FintypeCat.incl` of finite sets
into types identifies `Aut F` with `Aut (F ⋙ FintypeCat.incl)`. This is an isomorphism of
topological groups from Mathlib's profinite topology on `Aut F`
(`Mathlib.CategoryTheory.Galois.Topology`) to the topology `fibreAutomorphismTopology` induced by
the action on the fibres, and it does not change the action on any fibre.

Source: [The Stacks project authors, *The Stacks Project* (Tag 0BMQ)][stacks-project], the
topology on `Aut(F)` induced from the product of the discrete groups `Aut(F(X))`,
[The Stacks project authors, *The Stacks Project* (Tag 0BMR)][stacks-project], and
[The Stacks project authors, *The Stacks Project* (Tag 0BNC)][stacks-project].
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

universe u v w

namespace MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

attribute [local instance] fibreAutomorphismTopology

variable {C : Type v} [Category.{w} C]

/-- For a functor `F` to finite sets, whiskering with the inclusion of finite sets into types is an
isomorphism of topological groups from `Aut F`, with Mathlib's profinite topology, onto
`Aut (F ⋙ FintypeCat.incl)`, with the topology `fibreAutomorphismTopology` induced by the action
on the fibres. -/
def autContinuousMulEquivIncl (F : C ⥤ FintypeCat.{u}) :
    Aut F ≃ₜ* Aut (F ⋙ FintypeCat.incl) :=
  let G := F ⋙ FintypeCat.incl
  let e : Aut F ≃* Aut G :=
    ((ObjectProperty.fullyFaithfulι _).whiskeringRight C).autMulEquivOfFullyFaithful F
  -- Each fibre component of `e` factors through the discrete group `Aut (F.obj Y)`.
  have he : Continuous e := by
    let (Y : C) : TopologicalSpace (Equiv.Perm (G.obj Y)) := ⊥
    let (Y : C) : DiscreteTopology (Equiv.Perm (G.obj Y)) := ⟨rfl⟩
    change @Continuous _ _ _ (TopologicalSpace.induced (componentEmbedding G) inferInstance) e
    refine continuous_induced_rng.2 (continuous_pi fun Y ↦ ?_)
    let g (a : Aut (F.obj Y)) : Equiv.Perm (G.obj Y) := (FintypeCat.incl.mapIso a.asIso).toEquiv
    have hg : Continuous g := continuous_of_discreteTopology
    exact hg.comp ((continuous_apply Y).comp (autEmbedding_isClosedEmbedding F).continuous)
  -- The fibre topology is Hausdorff: `componentEmbedding G` is injective into a product of
  -- discrete groups.
  have : T2Space (Aut G) := by
    let (Y : C) : TopologicalSpace (Equiv.Perm (G.obj Y)) := ⊥
    let (Y : C) : DiscreteTopology (Equiv.Perm (G.obj Y)) := ⟨rfl⟩
    have hinj : Function.Injective (componentEmbedding G) := by
      intro σ τ h
      ext Y a
      exact congrArg (fun p : Equiv.Perm (G.obj Y) ↦ p a) (congrFun h Y)
    change @T2Space (Aut G) (TopologicalSpace.induced (componentEmbedding G) inferInstance)
    exact @T2Space.of_injective_continuous _ _
      (TopologicalSpace.induced (componentEmbedding G) _) _ _ _ hinj continuous_induced_dom
  { e with
    continuous_toFun := he
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) he }

/-- `autContinuousMulEquivIncl F` does not change the action on any fibre. -/
@[simp]
theorem autContinuousMulEquivIncl_apply_asIso_hom_app (F : C ⥤ FintypeCat.{u}) (σ : Aut F)
    (Y : C) :
    (autContinuousMulEquivIncl F σ).asIso.hom.app Y = FintypeCat.incl.map (σ.asIso.hom.app Y) :=
  rfl

end MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
