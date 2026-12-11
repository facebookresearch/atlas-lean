/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Deterministic oracle averaging and the cost of unqueried coordinates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25; the book lower-bounds queries for quarter-error averaging
on the cube; here every finite-domain transcript is bounded at arbitrary tolerance, with a
matching estimator. -/

@[expose] public section
namespace Complexity.AdaptiveOracleAverage

open Finset
variable {I : Type*}

/-- **Adaptive real-valued oracle algorithm.** A deterministic query tree either reports a
real estimate or requests the oracle value at one position. The entire next subtree can
depend on the reported value. An index may be queried more than once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25; the proof allows later queries to depend on earlier
answers; here a query tree models real answers and repeated indices explicitly. -/
inductive Algorithm (I : Type*) where
  | report (y : ℝ)
  | query (i : I) (next : ℝ → Algorithm I)

/-- **Execution with the queried positions.** Given a real oracle and a deterministic query
tree, follow its answers until a leaf is reached. Return both the estimate and the full list
of indices it queried, in order and with repetitions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25; the proof records the all-zero response path; here
execution records indices, in order with repetitions, for every oracle. -/
def run (f : I → ℝ) : Algorithm I → ℝ × List I
  | .report y => (y, [])
  | .query i next => let (y, qs) := run f (next (f i)); (y, i :: qs)

private theorem agree (f g : I → ℝ) (A : Algorithm I)
    (h : ∀ i ∈ (run f A).2, g i = f i) : run g A = run f A := by
  induction A with
  | report => rfl
  | query i next ih =>
    have hi := h i (List.mem_cons_self ..)
    have ht := ih (f i) (fun j hj ↦ h j (List.mem_cons_of_mem i hj))
    simp only [run, hi, ht]

variable [Fintype I]

/-- **Distinct queries required on every valid transcript.** On a finite nonempty domain of
size $N$, assume a deterministic tree always approximates the mean of a $[0,1]$-valued
oracle to within $e$. On each such input, if $s$ distinct indices were queried, then
$N-s\le 2Ne$. Repeating queries does not help. In particular $e=1/4$ forces $s\ge N/2$,
including for the Boolean cube of size $2^m$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25; uses the all-zero path for the 2ᵐ/2 lower bound at error
1/4; here N−s≤2Nε holds on every valid transcript, counting distinct queries. -/
theorem required [Nonempty I] [DecidableEq I] (A : Algorithm I) {e : ℝ}
    (hA : ∀ f : I → ℝ, (∀ i, f i ∈ Set.Icc 0 1) →
      |(run f A).1 - (∑ i, f i) / Fintype.card I| ≤ e) (f : I → ℝ) (hf : ∀ i, f i ∈ Set.Icc 0 1) :
    (Fintype.card I : ℝ) - (run f A).2.toFinset.card ≤ 2 * Fintype.card I * e := by
  classical
  let S := (run f A).2.toFinset
  let lo (i : I) := if i ∈ S then f i else 0
  let hi (i : I) := if i ∈ S then f i else 1
  have same (g : I → ℝ) (hg : ∀ i ∈ S, g i = f i) : run g A = run f A :=
    agree _ _ _ (fun i he ↦ hg i (List.mem_toFinset.mpr he))
  have lh := hA lo (fun i ↦ by dsimp [lo]; split <;> simp [hf])
  have uh := hA hi (fun i ↦ by dsimp [hi]; split <;> simp [hf])
  rw [same lo (fun i h ↦ by simp [lo,h])] at lh
  rw [same hi (fun i h ↦ by simp [hi,h])] at uh
  have diff : (∑ i, hi i) - ∑ i, lo i = (Fintype.card I : ℝ) - S.card := by
    rw [← sum_sub_distrib]; have h (i : I) : hi i - lo i = if i ∈ Sᶜ then 1 else 0 := by
      by_cases hh : i ∈ S <;> simp [hi,lo,hh]
    simp_rw [h]; rw [sum_boole, filter_mem_eq_inter, univ_inter, card_compl,
      Nat.cast_sub (card_le_univ _)]
  have hN : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hd : ((∑ i, hi i) - ∑ i, lo i) / Fintype.card I ≤ 2*e := by
    rw [sub_div]; linarith [(abs_le.mp lh).2, (abs_le.mp uh).1]
  rw [diff] at hd; simpa only [mul_right_comm (2 : ℝ) e _] using (div_le_iff₀ hN).mp hd

/-- **Summation query tree.** Given a list of positions and an initial real total, add each
queried value to the total and divide the result by the designated population size. Repeated
positions are added repeatedly. Division by zero returns zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25; the proposition gives a query lower bound, not a summation
algorithm; this list-driven query tree is defined here for the matching estimator. -/
noncomputable def sweep (N : ℕ) (c : ℝ) : List I → Algorithm I
  | [] => .report (c / N)
  | j::js => .query j (fun v ↦ sweep N (c+v) js)

omit [Fintype I] in
private lemma sweep_run (f : I → ℝ) (xs : List I) (N : ℕ) (c : ℝ) :
    run f (sweep N c xs) = ((c + (xs.map f).sum)/N, xs) := by
  induction xs generalizing c with
  | nil => simp [sweep, run]
  | cons i xs ih => simp [sweep, run, ih, add_assoc]

/-- **Midpoint estimator for a fixed query set.** On a finite domain of $N$ positions, query
each member of a specified set $S$ exactly once. Treat every unobserved value as one half
when reporting the average. The estimator divides by $N$, using zero if the domain is empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25; the book gives only the quarter-error lower bound. The
fixed-set estimator assigning 1/2 to unseen entries is constructed here. -/
noncomputable def midpoint (S : Finset I) : Algorithm I :=
  sweep (Fintype.card I) (((Fintype.card I : ℝ) - S.card)/2) S.toList

/-- **Sharp error for a fixed query budget.** On a finite nonempty domain, the midpoint
estimator queries precisely the specified $s$ positions and always estimates the mean of a
$[0,1]$-valued oracle to within $(N-s)/(2N)$. This attains the lower bound for deterministic
adaptive algorithms with the same budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25; the book proves a lower bound at error 1/4. The matching
upper bound (N−s)/(2N) and exact fixed query set of the midpoint tree are proved here. -/
theorem midpoint_spec [Nonempty I] (S : Finset I) (f : I → ℝ) (hf : ∀ i, f i ∈ Set.Icc 0 1) :
    (run f (midpoint S)).2 = S.toList ∧
      |(run f (midpoint S)).1 - (∑ i, f i) / Fintype.card I| ≤
        ((Fintype.card I : ℝ) - S.card) / (2 * Fintype.card I) := by
  classical
  rw [midpoint,sweep_run]; refine ⟨rfl, ?_⟩
  have hsum : (S.toList.map f).sum = ∑ i ∈ S, f i := by simp
  have split := sum_add_sum_compl S f
  have hn : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have lo : 0 ≤ ∑ i ∈ Sᶜ, f i := sum_nonneg fun i _ ↦ (hf i).1
  have hi : ∑ i ∈ Sᶜ, f i ≤ (Fintype.card I : ℝ) - S.card := by
    simpa [card_compl, Nat.cast_sub (card_le_univ _)] using
      sum_le_sum (s := Sᶜ) (fun i _ ↦ (hf i).2)
  dsimp only; rw [hsum, ← split, ← sub_div, abs_div, abs_of_pos hn, ← div_div]
  apply div_le_div_of_nonneg_right _ hn.le; rw [abs_le]; constructor <;> linarith

end Complexity.AdaptiveOracleAverage
