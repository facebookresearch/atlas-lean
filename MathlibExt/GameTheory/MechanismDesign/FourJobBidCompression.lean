/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Compressing a line of local bid updates -/

@[expose] public section
namespace MathlibExt.GameTheory.FourJobBidCompression

/-- **Outgoing residual bid of a job segment.** Write the nonnegative whole-unit
job values with the output end first. At each job, a standing bid $x$ from the
previous edge leaves a new bid of $\max(v-x,0)$ for the next edge. An empty segment
just passes the input through. Compare segments by their entire price responses,
not only their bids at zero or at an input too large to be met.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.3, p. 285, specifies the local bid
update. The varying input and segment convention are defined here. -/
def bid : List ℕ → ℕ → ℕ
  | [], x => x
  | v::L, x => v - bid L x

-- Since `[2, 1]` and `[2, 1, 1, 2]` agree at input zero and at every input at least two, an
-- interior price experiment can detect a genuine need for a longer local market.
/-- **Four jobs suffice to reproduce every line, and are sometimes necessary.**
Write $b_L(x)$ for the outgoing bid of the line $L$ at input $x$. For every nonempty
line $L$ there are $l, w, t \in \mathbb{N}$ such that $b_L(x) = l + \min(w, \max(x - t, 0))$
for every input $x$, or $b_L(x) = l + w - \min(w, \max(x - t, 0))$ for every input $x$
(a rising or falling ramp of slope one between two plateaus, constant when $w = 0$).
For every line $L$, the empty one included, some line $Q$ of at most four jobs has
$b_Q(x) = b_L(x)$ for every input $x$. Let $M$ be the line with values $2, 1, 1, 2$
(output end first). Every line $Q$ with $b_Q(x) = b_M(x)$ for every input $x$ has at
least four jobs. The two-job line with values $2, 1$ has the same bid as $M$ at
input $0$ and at every input $x \ge 2$, but not at input $1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.3, p. 285, gives the residual rule.
The representation and the necessary number of jobs are derived here. -/
theorem compression : let ramp := fun (rise : Bool) (l w t x : ℕ) =>
      l + (if rise then min w (x - t) else w - min w (x - t))
    (∀ L : List ℕ, L≠[] → ∃ rise l w t,∀ x, bid L x=ramp rise l w t x) ∧
      (∀ L : List ℕ,∃ Q : List ℕ, Q.length≤4 ∧ ∀ x, bid Q x=bid L x) ∧
        (∀ Q : List ℕ, (∀ x, bid Q x=bid [2, 1, 1, 2] x) → 4≤Q.length) ∧
        bid [2, 1] 0=bid [2, 1, 1, 2] 0 ∧ (∀ x≥2, bid [2, 1] x=bid [2, 1, 1, 2] x) ∧
        bid [2, 1] 1≠bid [2, 1, 1, 2] 1 := by
  intro ramp
  have form (L : List ℕ) (live : L≠[]) : ∃ rise l w t,∀ x, bid L x=ramp rise l w t x := by
    induction L with
    | nil => exact False.elim (live rfl)
    | cons v L ih =>
      by_cases e : L=[]
      · subst L; exact ⟨false, 0, v, 0, fun x => by dsimp [bid, ramp]; omega⟩
      · obtain ⟨r, l, w, t, H⟩ := ih e; cases r
        · refine ⟨true, v - (l + w), (v - l) - (v - (l + w)), t + (l + w - v), ?_⟩
          intro x; rw [bid, H]; dsimp [ramp]; omega
        · refine ⟨false, v - (l + w), (v - l) - (v - (l + w)), t, ?_⟩
          intro x; rw [bid, H]; dsimp [ramp]; omega
  refine ⟨form, ?_, ?_, by decide, ?_, by decide⟩
  · intro L; by_cases e : L=[]
    · exact ⟨L, by simp [e], fun _ => rfl⟩
    obtain ⟨r, l, w, t, H⟩ := form L e; cases r
    · exact ⟨[l + w, w, t + w], by simp, fun x => by rw [H]; dsimp [bid, ramp]; omega⟩
    · exact ⟨[l + w, w, w, t + w], by simp, fun x => by rw [H]; dsimp [bid, ramp]; omega⟩
  · intro Q H; have a := H 0; have b := H 1; have c := H 2
    rcases Q with _|⟨i, tail⟩; · norm_num [bid] at a
    rcases tail with _|⟨j, tail⟩; · dsimp [bid] at a b c; omega
    rcases tail with _|⟨k, tail⟩; · dsimp [bid] at a b c; omega
    rcases tail with _|⟨z, tail⟩; · dsimp [bid] at a b c; omega
    simp
  · intro x hx; dsimp [bid]; omega

end MathlibExt.GameTheory.FourJobBidCompression
