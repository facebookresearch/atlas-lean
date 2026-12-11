/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Distance from a matched profile to a blocking pair -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BlockingPairDistance

/-- **Stability of a diagonal matching.** Index both sides of a perfect one-to-one matching
by the same labels so that partner $i$ is matched to partner $i$. The left agent $i$ values
right agent $j$ at $u_{ij}$, and the right agent $j$ values left agent $i$ at $v_{ji}$.
A nonmatched pair blocks only if both comparisons are strict; indifference is not enough.
No restriction is imposed on ties among other alternatives.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.1, p. 180, defines instability via partners
who prefer each other. The cardinal diagonal-table and tie convention are specified here. -/
def Stable {I : Type*} (u v : I → I → ℝ) := ∀ i j, i ≠ j → ¬(u i i < u i j ∧ v j j < v j i)

/-- **Exact radius test for entrywise perturbations.** Suppose each entry of both utility
tables may be changed independently by at most $r≥0$. The original matching remains stable
for every such change exactly when each nonmatched pair has at least one agent whose current
partner advantage is at least $2r$. Equality suffices to prevent a strict block. In testing
necessity, decreasing all current-partner values and increasing all other values by $r$
creates all possible strict blocks simultaneously.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.1, p. 180, compares both agents' preferences.
The universal utility-error criterion and its worst tables are proved here. -/
theorem robust_iff {I : Type*} (u v : I → I → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ U V : I → I → ℝ, (∀ i j, |U i j - u i j| ≤ r) → (∀ i j, |V i j - v i j| ≤ r) → Stable U V) ↔
      ∀ i j, i ≠ j → 2 * r ≤ u i i - u i j ∨ 2 * r ≤ v j j - v j i := by
  classical
  constructor
  · intro all i j ne; let bad := fun (a : I → I → ℝ) (x y : I) => a x y + (if x=y then -r else r)
    have bound (a : I → I → ℝ) (x y) : |bad a x y - a x y| ≤ r := by
      dsimp [bad]; split_ifs <;> simp [abs_of_nonneg hr]
    have h := all (bad u) (bad v) (bound u) (bound v) i j ne
    simp only [bad, ite_true, ite_eq_right ne, ite_eq_right ne.symm] at h; by_contra! z
    exact h ⟨by linarith [z.1], by linarith [z.2]⟩
  · intro margin U V e f i j ne h
    rcases margin i j ne with a|a
    · linarith [(abs_le.mp (e i i)).1, (abs_le.mp (e i j)).2, h.1]
    · linarith [(abs_le.mp (f j j)).1, (abs_le.mp (f j i)).2, h.2]

private theorem one_side (g x y : ℝ) (need : g ≤ y - x) : (max 0 g) ^ 2 / 2 ≤ x ^ 2 + y ^ 2 := by
  rcases le_total g 0 with neg|pos
  · rw [max_eq_left neg]; nlinarith [sq_nonneg x, sq_nonneg y]
  · rw [max_eq_right pos]; nlinarith [sq_nonneg (x + y),
      mul_nonneg (sub_nonneg.mpr need) (show 0 ≤ y - x + g by linarith)]

/-- **Minimum squared utility change for a prescribed pair.** Consider two agents currently
matched to other partners. Let $g,h$ be their current-partner advantages, and require both
to favor the new pair by at least margin $e$. With independent adjustments to the four
involved utility entries, the least sum of squared changes is
$(\max(0,g+e)^2+\max(0,h+e)^2)/2$. It is attained by splitting each positive deficit evenly
between lowering the old value and raising the new one. Other entries need not change. For
$e>0$ the resulting pair is strictly blocking; at zero the result concerns weak improvements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.1, p. 180, defines a strict blocking pair.
This prescribed-margin squared-distance result is proved here. -/
theorem squared_cost (g h e : ℝ) : let a := max 0 (g + e); let b := max 0 (h + e)
    IsLeast {v : ℝ | ∃ x y z t : ℝ, g + e ≤ y - x ∧ h + e ≤ t - z ∧ v=x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2}
      ((a ^ 2 + b ^ 2) / 2) := by
  intro a b; constructor
  · refine ⟨-a / 2, a / 2,-b / 2, b / 2, ?_, ?_, by ring⟩
    · linarith [show g + e ≤ a from le_max_right ..]
    · linarith [show h + e ≤ b from le_max_right ..]
  · rintro _ ⟨x, y, z, t, need₁, need₂, rfl⟩
    linarith [one_side (g + e) x y need₁, one_side (h + e) z t need₂]

end MathlibExt.GameTheory.BlockingPairDistance
