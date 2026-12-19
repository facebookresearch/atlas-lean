/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sharp clipped bounds for approximate conditional choices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, the method of conditional expectations, pp. 59–60. Vadhan follows a path using conditional
averages. The exact root envelope for bounded leaf rewards and the tolerance interchange are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BoundedConditionalPathOrder

/-- **Largest parent mean allowed above one selected child.** With two equally
likely branches, the other mean may exceed the selected one by at most $e$ and may not
exceed one. The formula applies for child rewards in the unit interval and $e$ nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, the method of conditional expectations, pp. 59–60. Vadhan uses binary conditional averages.
This clipped parent envelope for inexact comparisons is defined here. -/
noncomputable def lift (e v : ℝ) := (v+min 1 (v+e))/2

/-- **The clipped backward recursion is sharp and adjacent tolerances can be ordered.**
Fix a terminal value in $[0,1]$ and nonnegative local allowances along a fair binary path.
At each fork the sibling is bounded by one and by the chosen continuation plus its allowance.
The largest root mean is obtained by composing the displayed upper envelopes from leaf to
root. It is attainable, not merely an additive upper bound. For $0\le a\le b$, putting
$a$ above $b$ gives at least as large an attainable root as the reverse order, and the
inequality can be strict. The comparison remains valid above any further prefix of forks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, the method of conditional expectations, pp. 59–60. Vadhan uses the conditional-expectation
method. The bounded path optimum and its order-sensitive interchange are established here. -/
theorem envelope (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    let valid := fun l : List ℝ ↦ ∀ e∈l,0 ≤ e
    let reach := fun (l : List ℝ) (z : ℝ) ↦ List.foldr (fun e R c ↦
      ∃ u s : ℝ,R u ∧ s∈Set.Icc (0:ℝ) 1 ∧ s ≤ u+e ∧ c=(u+s)/2) (fun x ↦ v=x) l z
    (∀ l,valid l → IsGreatest {r | reach l r} (l.foldr lift v)) ∧
      (∀ (l : List ℝ) (a b : ℝ),0 ≤ a → a ≤ b →
        l.foldr lift (lift b (lift a v)) ≤ l.foldr lift (lift a (lift b v))) ∧
      lift (1/2) (lift (1/8) (1/2)) < lift (1/8) (lift (1/2) (1/2)) := by
  intro valid reach
  have mono (e : ℝ) : Monotone (lift e) := by
    intro x y h; dsimp [lift]; gcongr
  have fold (l : List ℝ) : Monotone (fun z ↦ l.foldr lift z) := by
    induction l with
    | nil => exact monotone_id
    | cons e l ih => exact (mono e).comp ih
  have best (l : List ℝ) (ok : valid l) :
      IsGreatest {r | reach l r} (l.foldr lift v) ∧ (l.foldr lift v)∈Set.Icc (0:ℝ) 1 := by
    induction l with
    | nil => exact ⟨⟨rfl,fun _ h ↦ le_of_eq h.symm⟩,hv⟩
    | cons e l ih =>
      have ep := ok e (by simp); obtain ⟨⟨hit,bound⟩,lo,hi⟩ := ih (fun z hz ↦ ok z (by simp [hz]))
      let c := l.foldr lift v; let s := min 1 (c+e)
      have s0 : 0 ≤ s := le_min zero_le_one (add_nonneg lo ep)
      have s1 : s ≤ 1 := min_le_left ..; have se : s ≤ c+e := min_le_right ..
      refine ⟨⟨⟨c,s,hit,⟨s0,s1⟩,se,rfl⟩,?_⟩,?_⟩
      · intro r hr; obtain ⟨u,t,hu,ht,tol,rfl⟩ := hr
        have uc := bound hu; have ts : t ≤ s := le_min ht.2 (tol.trans (add_le_add_left uc _))
        change (u+t)/2 ≤ (c+s)/2; linarith only [ts,uc]
      · change 0 ≤ (c+s)/2 ∧ (c+s)/2 ≤ 1
        change 0 ≤ c at lo; change c ≤ 1 at hi; constructor <;> linarith
  refine ⟨fun l h ↦ (best l h).1,?_,by norm_num [lift]⟩
  intro l a b ha hab; apply fold; dsimp [lift]; simp only [min_def]
  split_ifs <;> linarith [hv.1,hv.2]

end MathlibExt.Probability.BoundedConditionalPathOrder
