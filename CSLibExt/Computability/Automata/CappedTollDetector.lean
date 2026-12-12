/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! # Capped payment and the six-state toll controller -/

@[expose] public section

namespace CappedToll

/-- **Payment controller with a saturated credit register.**
Given a natural threshold $K$ and a nonnegative integer weight for each input symbol, store the
credit in $\{0,\ldots,K\}$. Start at zero, add each weight up to the cap, and accept at the cap.
The accepting state is absorbing: excess payment is not returned or credited to a new trip.
At threshold zero even the empty input accepts.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.1 and §2.2, pp. 21–24, gives a six-state controller for a 25-cent toll.
The variable threshold and weight alphabet generalize its five-cent credit units. -/
def controller {α : Type*} (K : ℕ) (weight : α → ℕ) : DFA α (Fin (K+1)) where
  start := 0
  step q a := ⟨min K (q.val + weight a), by omega⟩
  accept := {q | q.val = K}

/-- **Exact credit after any stream of payments.**
Starting at credit $q\le K$, reading a word gives exactly the smaller of $K$ and the sum of
$q$ with all its input weights. Starting from zero, the word is accepted precisely when the
sum reaches or exceeds $K$, including words that overshoot in one step.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.1, pp. 21–22, describes the exact-credit states below the toll and the
saturated state. Here the interpretation is verified from every initial state and for any cap. -/
theorem credit_spec {α : Type*} (K : ℕ) (weight : α → ℕ) :
    (∀ (q : Fin (K+1)) (w : List α), ((controller K weight).evalFrom q w).val =
      min K (q.val + (w.map weight).sum)) ∧
    (∀ w : List α, w ∈ (controller K weight).accepts ↔ K ≤ (w.map weight).sum) := by
  have run (q : Fin (K+1)) (w : List α) : ((controller K weight).evalFrom q w).val =
      min K (q.val + (w.map weight).sum) := by
    induction w generalizing q with
    | nil => simp [Nat.le_of_lt_succ q.isLt]
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      change min K (min K (q.val + weight a) + _) = _
      simp only [List.map_cons,List.sum_cons]
      omega
  refine ⟨run, fun w => ?_⟩
  change ((controller K weight).evalFrom 0 w).val = K ↔ _
  rw [run]
  simp

/-- **Every credit level is needed when one-unit payments exist.**
Fix a natural threshold $K$ and a weight function on letters taking the value one at some
letter. Any finite deterministic automaton recognizing the capped-payment language has at
least $K+1$ states. The controller uses exactly that many. Arbitrary other letters, including
zero-weight ones, do not affect the lower bound.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.1, pp. 21–22, describes six distinguishable credit cases and a three-bit
memory for the toll. The general automaton lower bound for a unit-weight alphabet is proved here. -/
theorem state_lower_bound {α σ : Type*} [Fintype σ] (K : ℕ) (weight : α → ℕ) (a : α)
    (ha : weight a = 1) (D : DFA α σ) (hD : D.accepts = (controller K weight).accepts) :
    K+1 ≤ Fintype.card σ := by
  let u (i : ℕ) := List.replicate i a
  have obs (i k : ℕ) : u i ++ u k ∈ D.accepts ↔ K ≤ i+k := by
    rw [hD, (credit_spec K weight).2]
    simp [u,ha]
  have sep (i j : Fin (K+1)) (hij : i < j) : D.eval (u i.val) ≠ D.eval (u j.val) := by
    intro he
    let k := K-j.val
    have he' : D.eval (u i.val ++ u k) = D.eval (u j.val ++ u k) := by
      change D.evalFrom D.start _ = D.evalFrom D.start _
      simp only [D.evalFrom_of_append]
      exact congrArg (fun q => D.evalFrom q (u k)) he
    have same : (u i.val ++ u k ∈ D.accepts) ↔ (u j.val ++ u k ∈ D.accepts) := by
      simp only [DFA.mem_accepts,he']
    rw [obs,obs] at same
    have hj := j.isLt
    change i.val < j.val at hij
    dsimp [k] at same
    omega
  have inj : Function.Injective (fun i : Fin (K+1) => D.eval (u i.val)) := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (sep i j h he).elim
    · exact h
    · exact (sep j i h he.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

/-- **The five-, ten- and twenty-five-cent toll table.**
Index the three coins by $0,1,2$ in order of increasing value. The register stores units of
five cents and stops increasing at five. This six-state deterministic machine opens the gate
when a single trip has accrued at least 25 cents, without giving change.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.1, pp. 21–22 and §2.2, p. 24, specifies the three denominations and displays
the complete six-row transition table. The indices here are just encodings of those coins. -/
def toll : DFA (Fin 3) (Fin 6) :=
  controller 5 (fun a => if a = 0 then 1 else if a = 1 then 2 else 5)

/-- **Three bits suffice for the toll and two cannot suffice.**
For the six-state toll machine on a 25-cent threshold, the state can be encoded injectively in
three bits. Any deterministic recognizer over that coin alphabet whose state is an entire
$b$-bit word and whose language is the same must have $b\ge3$. This is persistent state only,
not a bound on the size of transition logic.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.1, p. 22, describes a three-bit memory for the six credit cases and §2.2,
p. 24 gives its transitions. We make sufficiency and necessity separate quantified statements. -/
theorem toll_memory : (∃ f : Fin 6 → Fin 3 → Bool, Function.Injective f) ∧
    ∀ (b : ℕ) (D : DFA (Fin 3) (Fin b → Bool)), D.accepts = toll.accepts → 3 ≤ b := by
  constructor
  · exact ⟨fun i j => i.val.testBit j.val, by decide⟩
  · intro b D he
    have h := state_lower_bound 5 _ (0 : Fin 3) (by rfl) D he
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    by_contra! hh
    have hc : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> contradiction

end CappedToll
