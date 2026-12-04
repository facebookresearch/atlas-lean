/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Polydisc.OpenSite
public import MathlibExt.Geometry.Manifold.OpenSubset
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Holomorphic complex polydisc bodies

The regular maps are literally complex `MDifferentiable` maps between the inherited manifolds
on complex polydisc opens. Their closure, locality, coordinate product, and inverse-composition
laws supply the reduced body site. These laws do not identify this site with a formal
Taylor-generated site or provide holomorphic substitution on infinitesimal thickenings.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped ContDiff

namespace SyntheticDifferentialGeometry.Holomorphic

open Polydisc

/-- The regular complex polydisc maps are the intrinsic `MDifferentiable` maps over `ℂ`,
with self models on the source and target complex coordinate spaces. -/
def complexMapClass : MapClass ℂ where
  IsMap := fun {P Q} f ↦ MDifferentiable (modelWithCornersSelf ℂ P.Ambient)
    (modelWithCornersSelf ℂ Q.Ambient) f
  id_mem _ := mdifferentiable_id
  comp_mem hf hg := hg.comp hf
  continuous hf := hf.continuous

instance : ConstantMapClass complexMapClass where
  const_mem _ _ _ := mdifferentiable_const

instance : ProductMapClass complexMapClass where
  fst_mem P Q := by
    apply (MDifferentiable.subtypeVal_comp_iff P.toOpen (productFstFun P Q)).mp
    exact (productLeft P Q).mdifferentiable.comp
      ((contMDiff_subtype_val (I := modelWithCornersSelf ℂ (product P Q).Ambient)
        (n := 1)).mdifferentiable one_ne_zero)
  snd_mem P Q := by
    apply (MDifferentiable.subtypeVal_comp_iff Q.toOpen (productSndFun P Q)).mp
    exact (productRight P Q).mdifferentiable.comp
      ((contMDiff_subtype_val (I := modelWithCornersSelf ℂ (product P Q).Ambient)
        (n := 1)).mdifferentiable one_ne_zero)
  lift_mem {R P Q} {f g} hf hg := by
    apply (MDifferentiable.subtypeVal_comp_iff (product P Q).toOpen (productLiftFun f g)).mp
    have hf' := (MDifferentiable.subtypeVal_comp_iff P.toOpen f).mpr hf
    have hg' := (MDifferentiable.subtypeVal_comp_iff Q.toOpen g).mpr hg
    exact (productMerge P Q).mdifferentiable.comp (hf'.prodMk_space hg')

/-- A complex point map locally holomorphic after centered inclusions containing each point
is intrinsically `MDifferentiable`; its target may be any complex charted space with model `I`. -/
lemma mdifferentiable_of_centered_local {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℂ E H} (P : Polydisc ℂ) (f : P.toOpen → M)
    (hlocal : ∀ x, ∃ (c : P.Ambient) (r : ℝ) (hr : 0 < r)
      (hsub : (centered c r hr).carrier ⊆ P.carrier),
      x ∈ Set.range (centeredInclusionFun P c r hr hsub) ∧
        MDifferentiable (modelWithCornersSelf ℂ P.Ambient) I
          (f ∘ centeredInclusionFun P c r hr hsub)) :
    MDifferentiable (modelWithCornersSelf ℂ P.Ambient) I f := by
  intro x
  obtain ⟨c, r, hr, hsub, hx, hreg⟩ := hlocal x
  let e := centeredInclusionFun_isOpenEmbedding P c r hr hsub
  let W : TopologicalSpace.Opens P.toOpen := ⟨Set.range (centeredInclusionFun P c r hr hsub),
    e.isOpen_range⟩
  let y : W := ⟨x, hx⟩
  have hinv := ((TopologicalSpace.Opens.isLocalDiffeomorph_inclusion
      (I := modelWithCornersSelf ℂ P.Ambient)
      (U := (centered c r hr).toOpen) (V := P.toOpen) hsub).contMDiff_toHomeomorph_symm
        (TopologicalSpace.Opens.isOpenEmbedding_of_le hsub)).mdifferentiable (by simp)
  have hcomp := hreg.comp hinv
  have hAt : MDifferentiableAt (modelWithCornersSelf ℂ P.Ambient) I (fun z : W ↦ f z.1) y :=
    (hcomp y).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
      (congrArg f (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply z))).symm)
  exact (mdifferentiableAt_subtype_iff W f y).mp hAt

/-- The inverse predicate for complex polydiscs is intrinsic complex `MDifferentiable`
regularity of the inverse on its open range. Centered inclusion inverses satisfy it,
and composition with a selected inverse preserves regularity for maps landing in its range. -/
instance complexLocalMapClass : LocalMapClass complexMapClass where
  IsInverse := fun {P Q} {f} hf ↦
    let W : TopologicalSpace.Opens Q.toOpen := ⟨Set.range f, hf.isOpen_range⟩
    MDifferentiable (M := W) (M' := P.toOpen) (modelWithCornersSelf ℂ Q.Ambient)
      (modelWithCornersSelf ℂ P.Ambient) hf.toHomeomorph.symm
  local_mem f hlocal := mdifferentiable_of_centered_local _ f hlocal
  inverse_comp_mem {P Q R} {f} hf {g} hinv hg hRange := by
    let W : TopologicalSpace.Opens Q.toOpen := ⟨Set.range f, hf.isOpen_range⟩
    have hg' : MDifferentiable (modelWithCornersSelf ℂ R.Ambient)
        (modelWithCornersSelf ℂ Q.Ambient) (fun x ↦ (⟨g x, hRange x⟩ : W)) :=
      (MDifferentiable.subtypeVal_comp_iff W _).mp hg
    exact hinv.comp hg'
  inclusion_mem P c r hr hsub :=
    (contMDiff_inclusion (I := modelWithCornersSelf ℂ P.Ambient) (n := 1)
      (U := (centered c r hr).toOpen) (V := P.toOpen) hsub).mdifferentiable one_ne_zero
  inclusion_inverse_mem P c r hr hsub :=
    ((TopologicalSpace.Opens.isLocalDiffeomorph_inclusion
      (I := modelWithCornersSelf ℂ P.Ambient)
      (U := (centered c r hr).toOpen) (V := P.toOpen) hsub).contMDiff_toHomeomorph_symm
        (TopologicalSpace.Opens.isOpenEmbedding_of_le hsub)).mdifferentiable (by simp)

end SyntheticDifferentialGeometry.Holomorphic

namespace SyntheticDifferentialGeometry

/-- Polydisc bodies with the chosen complex holomorphic regularity theory. -/
abbrev HolomorphicPolydisc := RegularPolydisc Holomorphic.complexMapClass

end SyntheticDifferentialGeometry
