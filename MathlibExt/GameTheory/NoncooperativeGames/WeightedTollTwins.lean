/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Anonymous tolls cannot separate two weighted routings -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.WeightedTollTwins

/-- **Route loads and untolled total latency.** Three indivisible users have weights
$1,5,2$. A bit mask from zero through seven lists the users taking the first route;
bit zero denotes the lightest user. The first latency is its load plus seven; the
second is its load plus four. Total latency charges every unit of traffic its own
route's latency. Tolls are transfers, not part of this objective.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.10, p. 168, asks about atomic
routing. The weighted network and cost function are defined here. -/
def load (m : Fin 8) : ℝ := (if m.val.testBit 0 then 1 else 0)+
  (if m.val.testBit 1 then 5 else 0) + (if m.val.testBit 2 then 2 else 0)

/-- **Two unequal-cost assignments have identical supporting tolls.** With route toll
difference $t$ (first minus second), each user compares its current per-unit cost with
the cost after moving all its own weight. The unique total-latency minimizer sends the
one- and two-unit users to the first route (mask five). For every real $t$ it is an
equilibrium exactly when the five-unit user alone on that route (mask two) is also an
equilibrium: both accept precisely $-6≤t≤0$. Both are strict equilibria for
$-6<t<0$. Total latencies are respectively 75 and 81. Thus no anonymous constant toll
makes every equilibrium efficient while supporting the optimum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.10, p. 168, compares equilibrium
costs. The impossibility of separating these weighted routings is proved here. -/
theorem inseparable :
    let C := fun m => load m * (7 + load m) + (8 - load m) * (12 - load m)
    let ok := fun (R : ℝ → ℝ → Prop) (t : ℝ) (m : Fin 8) => ∀ i : Fin 3,
      let w := (![1, 5, 2] : Fin 3 → ℝ) i
      if m.val.testBit i.val then R (7 + load m + t) (12 - load m + w)
      else R (12 - load m) (7 + load m + w + t)
    (∀ m, C 5 ≤ C m ∧ (C 5=C m ↔ m=5)) ∧ C 5=75 ∧ C 2=81 ∧
      (∀ t, (ok (· ≤ ·) t 5 ↔ t ∈ Set.Icc (-6) 0) ∧
        (ok (· ≤ ·) t 2 ↔ t ∈ Set.Icc (-6) 0) ∧
        (ok (· < ·) t 5 ↔ t ∈ Set.Ioo (-6) 0) ∧
        (ok (· < ·) t 2 ↔ t ∈ Set.Ioo (-6) 0)) ∧
      ¬ ∃ t, ok (· ≤ ·) t 5 ∧ ∀ m, ok (· ≤ ·) t m → C m=C 5 := by
  intro C ok
  have cases (R : ℝ → ℝ → Prop) t m : ok R t m ↔
      (let f := fun i : Fin 3 => let w := (![1, 5, 2] : Fin 3 → ℝ) i
        if (m : Fin 8).val.testBit i.val then R (7 + load m + t) (12 - load m + w)
        else R (12 - load m) (7 + load m + w + t)
       f 0 ∧ f 1 ∧ f 2) := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨a, b, c⟩ i; fin_cases i <;> assumption
  have windows t : (ok (· ≤ ·) t 5 ↔ t ∈ Set.Icc (-6) 0) ∧
      (ok (· ≤ ·) t 2 ↔ t ∈ Set.Icc (-6) 0) ∧
      (ok (· < ·) t 5 ↔ t ∈ Set.Ioo (-6) 0) ∧ (ok (· < ·) t 2 ↔ t ∈ Set.Ioo (-6) 0) := by
    simp only [cases, Set.mem_Icc, Set.mem_Ioo]; norm_num [load, Nat.testBit]; grind
  have low : C 5=75 := by norm_num [C, load, Nat.testBit]
  have high : C 2=81 := by norm_num [C, load, Nat.testBit]
  refine ⟨?_, low, high, windows, ?_⟩
  · intro m; fin_cases m <;> norm_num [C, load, Nat.testBit]
  · rintro ⟨t, good, all⟩; have e := all 2 ((windows t).2.1.2 ((windows t).1.1 good))
    linarith only [e, low, high]

end MathlibExt.GameTheory.WeightedTollTwins
