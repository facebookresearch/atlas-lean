/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Integer quantile coupling for ordered walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36. Vadhan sets up random walks on finite
directed graphs. The simultaneous order coupling and its endpoint certificate are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.IntegerQuantileWalkCoupling
open Finset
variable {n k : ℕ}

/-- **Prefix ticket count.** For a row of equally weighted integer tickets, count those
whose destination is at most the supplied cutoff. Division by the number of tickets gives
the row distribution function when the ticket set is nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36. The source gives row transitions on a
regular graph. The prefix count for a sorted ticket representation is local. -/
def prefixCount (r : Fin k → Fin n) (z : Fin n) := #{t | r t ≤ z}

/-- **One-ticket monotonicity criterion.** Take a finite ordered state space and rows of the
same length $k$ (possibly zero), each sorted by destination. Moving to a higher starting state
weakly decreases every prefix ticket count exactly when each fixed ticket acts monotonically on
starting states. When $k>0$, dividing the counts by $k$ reads this as: a single uniform ticket
simultaneously realizes the transitions from ordered states.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36. Vadhan evolves the law of a finite walk.
This discrete stochastic-order test on ordered adjacencies is derived here. -/
theorem tickets (R : Fin n → Fin k → Fin n) (sorted : ∀ x, Monotone (R x)) :
    (∀ x y, x ≤ y → ∀ z, prefixCount (R y) z ≤ prefixCount (R x) z) ↔
      ∀ t, Monotone (fun x ↦ R x t) := by
  classical
  constructor
  · intro h t x y xy; by_contra! bad
    let A := univ.filter fun u ↦ R x u ≤ R y t
    let B := univ.filter fun u ↦ R y u ≤ R y t
    let C := univ.filter fun u : Fin k ↦ u < t
    have ac : A ⊆ C := by
      intro u hu; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      by_contra! back; exact (not_lt_of_ge (mem_filter.mp hu).2) (bad.trans_le (sorted x back))
    have cb : C ⊂ B := by
      apply Finset.ssubset_iff_subset_ne.mpr; constructor
      · intro u hu; exact mem_filter.mpr ⟨mem_univ _,sorted y (mem_filter.mp hu).2.le⟩
      · intro eq; have bt : t ∈ B := by simp [B]
        rw [← eq] at bt; simp [C] at bt
    exact (not_lt_of_ge (h x y xy (R y t))) ((card_le_card ac).trans_lt (card_lt_card cb))
  · intro h x y xy z; apply card_le_card; intro t ht
    exact mem_filter.mpr ⟨mem_univ _,(h t xy).trans (mem_filter.mp ht).2⟩

/-- **Path from a fixed ticket tape.** Read a list of tickets in chronological order,
using the same update table on each draw. This definition does not require the entries of a
tape to be independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36. Vadhan describes taking successive random
edges. This function evaluates a walk on one fixed sequence of tickets. -/
def follow (R : Fin n → Fin k → Fin n) (x : Fin n) (ts : List (Fin k)) : Fin n :=
  ts.foldl R x

/-- **Extreme trajectories certify simultaneous coalescence.** If every ticket preserves
state order, a fixed tape acts constantly on a finite nonempty chain precisely when it sends
the two endpoints to the same state. For any two initial states and any natural weights on a
finite family of tapes, the total weight of tapes on which their paths differ is at most the
total weight of tapes on which the paths from the two endpoints differ. When the total weight is
positive, dividing both sides by it bounds the probability of differing by the endpoint
disagreement probability; the tickets on a tape may be correlated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36. The source studies mixing by matrix norms.
The extremal coalescence certificate is a coupling argument derived here. -/
theorem endpoints {m : ℕ} (R : Fin (m + 1) → Fin k → Fin (m + 1))
    (mono : ∀ t, Monotone (fun x ↦ R x t)) (ts : List (Fin k)) :
    (follow R 0 ts = follow R (Fin.last m) ts ↔ ∀ x y, follow R x ts=follow R y ts) ∧
      ∀ {A : Type} [Fintype A] (p : A → ℕ) (T : A → List (Fin k)) x y,
        (∑ a, if follow R x (T a) = follow R y (T a) then 0 else p a) ≤
          ∑ a, if follow R 0 (T a) = follow R (Fin.last m) (T a) then 0 else p a := by
  have order (l : List (Fin k)) : Monotone (fun x ↦ follow R x l) := by
    induction l with
    | nil => exact monotone_id
    | cons t l ih => exact ih.comp (mono t)
  have collapse (l : List (Fin k)) (eq : follow R 0 l=follow R (Fin.last m) l) (x : Fin (m + 1)) :
      follow R x l=follow R 0 l :=
    le_antisymm ((order l (Fin.le_last x)).trans_eq eq.symm) (order l (Fin.zero_le x))
  refine ⟨⟨fun h x y ↦ (collapse ts h x).trans (collapse ts h y).symm,fun h ↦ h _ _⟩,?_⟩
  intro A inst p T x y; apply sum_le_sum; intro a _
  by_cases eq : follow R 0 (T a)=follow R (Fin.last m) (T a)
  · simp [eq,collapse _ eq x,collapse _ eq y]
  · simp [eq]; split_ifs <;> omega

end MathlibExt.Probability.IntegerQuantileWalkCoupling
