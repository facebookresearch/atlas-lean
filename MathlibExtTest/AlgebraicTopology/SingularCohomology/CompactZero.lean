/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.CompactZero
import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.Algebra.Category.Grp.Zero

/-! # Tests for relative and compactly supported zeroth cohomology -/

noncomputable section
open CategoryTheory Limits Opposite TopologicalSpace Set Function AlgebraicTopology ComponentSupport
namespace CompactZeroTest

-- A closed interval in the real line is an actual zero stage. This applies to the entire
-- stage, not just its image in the direct limit.
example (K : Compacts ℝ) (G : AddCommGrpCat.{0}) : IsZero ((stages (TopCat.of ℝ) G).obj K) := by
  let X := TopCat.of ℝ
  have : NoncompactSpace X := inferInstanceAs (NoncompactSpace ℝ)
  have : PathConnectedSpace X := inferInstanceAs (PathConnectedSpace ℝ)
  have := AddCommGrpCat.isZero_iff_subsingleton.mp (isZero_of_noncompact X G)
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr ((stage_injective X G K).subsingleton)

-- Add one isolated point to the line. Its singleton support carries a nonzero class all the
-- way to the colimit, despite noncompactness of the entire space.
private def label : C(ℝ ⊕ Unit, ℤ) :=
  ⟨Sum.elim (fun _ => 0) (fun _ => 1), continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩⟩
private def labels (q : ZerothHomotopy (ℝ ⊕ Unit)) : ℤ :=
  zerothHomotopyDiscreteEquiv (TopCat.zerothHomotopyMap (TopCat.ofHom label) q)

example :
    let X := TopCat.of (ℝ ⊕ Unit)
    let G := AddCommGrpCat.of ℤ
    let K : Compacts (ℝ ⊕ Unit) := {Sum.inr ()}
    NoncompactSpace X ∧ ∃ c : (stages X G).obj K,
      (coordinates X G (colimit.ι (stages X G) K c)).val (.mk (Sum.inr ())) = 1 ∧
      ∀ x : ℝ, (coordinates X G (colimit.ι (stages X G) K c)).val (.mk (Sum.inl x)) = 0 := by
  intro X G K
  refine ⟨(Topology.IsClosedEmbedding.inl (X := ℝ) (Y := Unit)).noncompactSpace, ?_⟩
  let P := TopPair.ofSubset (X := X) (K : Set X)ᶜ
  let v : vanishing G P := ⟨labels, by
    funext x; obtain ⟨x, hx⟩ := x
    cases x with
    | inl a => rfl
    | inr b => exact False.elim (hx (by cases b; rfl))⟩
  let c := (relative G P).symm v
  have e := coordinates_ι X G K c
  change _ = ((relative G P) ((relative G P).symm v)).val at e
  rw [AddEquiv.apply_symm_apply] at e
  exact ⟨c, by rw [e]; rfl, fun _ => by rw [e]; rfl⟩

-- In a compact totally disconnected space a single compact bound can contain infinitely
-- many nonzero component values. Finite support on the set of components would be wrong.
example :
    let X := TopCat.of (ℕ → Bool)
    let G := AddCommGrpCat.of ℤ
    ∃ z : ↥(colimit (stages X G)), (Function.support (coordinates X G z).val).Infinite := by
  intro X G
  have : CompactSpace X := inferInstanceAs (CompactSpace (ℕ → Bool))
  let v : supported X G := ⟨fun _ => 1, ⟨Set.univ, isCompact_univ⟩,
    fun x hx => False.elim (hx (Set.mem_univ x))⟩
  refine ⟨(coordinates X G).symm v, ?_⟩; rw [AddEquiv.apply_symm_apply]
  have : Infinite (ZerothHomotopy X) :=
    Infinite.of_injective _ (zerothHomotopyDiscreteEquiv (X := ℕ → Bool)).symm.injective
  change (Function.support (fun _ : ZerothHomotopy X => (1 : ℤ))).Infinite
  exact Set.infinite_univ.mono (fun _ _ => one_ne_zero)

end CompactZeroTest
