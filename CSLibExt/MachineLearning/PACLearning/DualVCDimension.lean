/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VCDimension

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! # The evaluation dual of a Boolean concept class -/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- The evaluation dual of a Boolean concept class `C` is a class on the subtype of
concepts belonging to `C`. For each point `x` in the original domain, it contains the
concept that labels `c` by the value of `c` at `x`. -/
def evaluationDual {α : Type*} (C : ConceptClass α Bool) : ConceptClass C Bool :=
  Set.range fun x : α => fun c : C => c.val x

/-- If the concepts in `G` pulled back along `φ` shatter `W`, then `φ` is injective on
`W` and `G` shatters the image of `W`. -/
theorem SetShatters.of_pullback {α β : Type*} {G : ConceptClass α Bool} {φ : β → α}
    {W : Set β} (h : SetShatters ((fun g : α → Bool => g ∘ φ) '' G) W) :
    Set.InjOn φ W ∧ SetShatters G (φ '' W) := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨_, ⟨g, _, rfl⟩, hg⟩ := h {a} (Set.singleton_subset_iff.mpr ha)
    have hga : g (φ a) = true := ((Set.ext_iff.mp hg a).mpr (Set.mem_singleton a)).1
    have hgb : g (φ b) = true := hab ▸ hga
    have hb' : b ∈ ({a} : Set β) := (Set.ext_iff.mp hg b).mp ⟨hgb, hb⟩
    exact (Set.mem_singleton_iff.mp hb').symm
  · intro V hV
    obtain ⟨_, ⟨g, hg, rfl⟩, htrace⟩ := h (φ ⁻¹' V ∩ W) Set.inter_subset_right
    refine ⟨g, hg, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨hy, a, ha, rfl⟩
      exact ((Set.ext_iff.mp htrace a).mp ⟨hy, ha⟩).1
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := hV hy
      exact ⟨((Set.ext_iff.mp htrace a).mpr ⟨hy, ha⟩).1, hV hy⟩

/-- **Assouad's dual VC bound.** If every finite set shattered by `C` has at most `d`
points, then every finite subfamily shattered by the evaluation dual has fewer than
`2 ^ (d + 1)` concepts. See Moran and Yehudayoff, [*Sample Compression Schemes for VC
Classes*](https://arxiv.org/abs/1503.06960), Claim 1.5. For finite set families on a finite
ground set, Mathlib gives the corresponding bound `Finset.vcDim_dualFamily_le`. -/
theorem SetShatters.card_lt_of_evaluationDual {α : Type*} {C : ConceptClass α Bool}
    {d : ℕ} (hd : ∀ T : Finset α, SetShatters C ↑T → T.card ≤ d)
    {S : Finset C} (hS : SetShatters (evaluationDual C) ↑S) : S.card < 2 ^ (d + 1) := by
  classical
  by_contra! hlarge
  have hcard : Fintype.card (Fin (d + 1) → Bool) ≤ Fintype.card S := by
    simpa only [Fintype.card_pi_const, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe]
      using hlarge
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let code : (Fin (d + 1) → Bool) ↪ C := e.trans ⟨Subtype.val, Subtype.val_injective⟩
  -- In the dual, the `i`th bit slice is realized by evaluation at one point.
  have hrow (i : Fin (d + 1)) : ∃ x : α, ∀ w, (code w).val x = true ↔ w i = true := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hS (code '' {w | w i = true}) (by
      rintro _ ⟨w, _, rfl⟩
      exact (e w).property)
    refine ⟨x, fun w => ?_⟩
    have hw : code w ∈ (↑S : Set C) := (e w).property
    have hmem : (code w).val x = true ↔ code w ∈ code '' {v | v i = true} := by
      simpa only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hw, and_true]
        using Set.ext_iff.mp hx (code w)
    refine hmem.trans ⟨?_, fun hw => ⟨w, hw, rfl⟩⟩
    rintro ⟨v, hv, hvw⟩
    rwa [code.injective hvw] at hv
  choose x hx using hrow
  -- Every labeling of the coordinates is realized by its coded concept. Pullback
  -- shattering then gives distinct points and shattering of their image.
  have hcoords : SetShatters ((fun c : α → Bool => c ∘ x) '' C) Set.univ := by
    intro U _
    let w : Fin (d + 1) → Bool := fun i => decide (i ∈ U)
    refine ⟨_, ⟨(code w).val, (code w).property, rfl⟩, ?_⟩
    ext i
    simpa only [Set.inter_univ, Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply,
      w, decide_eq_true_eq] using hx i w
  obtain ⟨hinj, himage⟩ := hcoords.of_pullback
  let points : Fin (d + 1) ↪ α := ⟨x, fun _ _ h => hinj (Set.mem_univ _) (Set.mem_univ _) h⟩
  have hshatters : SetShatters C ↑(Finset.univ.map points) := by
    rw [Finset.coe_map, Finset.coe_univ]
    exact himage
  have hle : d + 1 ≤ d := by
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using hd _ hshatters
  exact (Nat.not_succ_le_self d) hle

end Cslib.MachineLearning.PACLearning
