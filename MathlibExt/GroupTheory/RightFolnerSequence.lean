/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Right Følner sequences

A right Følner sequence consists of finite nonempty sets whose relative symmetric difference
with each fixed right translate tends to zero. No nesting or exhaustion is required.

## References

* T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
  [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Definition 5.1 and (5.1)–(5.3).
-/

@[expose] public section

open Filter
open scoped Topology symmDiff

namespace RightFolner

variable {G : Type*} [Group G]

/-- The image of a finite set under multiplication on the right by `g`. -/
def translate (F : Finset G) (g : G) : Finset G := F.map (Equiv.mulRight g).toEmbedding

/-- Right translation preserves the size of a finite set. -/
@[simp] theorem card_translate (F : Finset G) (g : G) : (translate F g).card = F.card :=
  Finset.card_map _

variable [DecidableEq G]

/-- The size of the symmetric difference with a right translate, divided by the original size. -/
noncomputable def boundaryRatio (F : Finset G) (g : G) : ℝ :=
  ((translate F g ∆ F).card : ℝ) / F.card

/-- The symmetric-difference ratio is twice the proportion of the set lost by right translation. -/
theorem boundaryRatio_eq_two_mul (F : Finset G) (g : G) :
    boundaryRatio F g = 2 * (((F \ translate F g).card : ℝ) / F.card) := by
  have hcard : (translate F g \ F).card = (F \ translate F g).card :=
    Finset.card_sdiff_comm (card_translate F g)
  rw [boundaryRatio, Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    hcard, Nat.cast_add, two_mul, add_div]

/-- A right Følner sequence is a sequence of nonempty finite subsets whose relative symmetric
boundaries under each fixed right translate tend to zero. There is no nesting condition. -/
def IsRightFolnerSequence (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ g : G, Tendsto (fun n ↦ boundaryRatio (F n) g) atTop (𝓝 0)

/-- One may replace the symmetric difference in a right Følner sequence by the one-sided
boundary `F n \ translate (F n) g`. -/
theorem isRightFolnerSequence_iff_sdiff (F : ℕ → Finset G) :
    IsRightFolnerSequence F ↔ (∀ n, (F n).Nonempty) ∧
      ∀ g : G, Tendsto (fun n ↦ ((F n \ translate (F n) g).card : ℝ) / (F n).card)
        atTop (𝓝 0) := by
  constructor
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun g ↦ ?_⟩
    have h' : Tendsto (fun n ↦ boundaryRatio (F n) g / 2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_div] using (h g).div_const (2 : ℝ)
    refine h'.congr' (Eventually.of_forall fun n ↦ ?_)
    rw [boundaryRatio_eq_two_mul]
    ring
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun g ↦ ?_⟩
    simpa only [boundaryRatio_eq_two_mul, mul_zero] using (h g).const_mul (2 : ℝ)

/-- For a finite set of group elements, all the individual boundary ratios are eventually
small at the same indices. -/
theorem IsRightFolnerSequence.eventually_boundaryRatio_lt {F : ℕ → Finset G}
    (h : IsRightFolnerSequence F) (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g ∈ K, boundaryRatio (F n) g < ε := by
  exact (Filter.eventually_all_finset K).mpr fun g _ ↦ (h.2 g).eventually (gt_mem_nhds hε)

/-- In a finite group, the constant sequence consisting of the whole group is right Følner. -/
theorem isRightFolnerSequence_univ [Fintype G] :
    IsRightFolnerSequence (fun _ : ℕ ↦ (Finset.univ : Finset G)) := by
  refine ⟨fun _ ↦ Finset.univ_nonempty, fun g ↦ ?_⟩
  simp [boundaryRatio, translate]

end RightFolner
