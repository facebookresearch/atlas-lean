/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
public import MathlibExt.GameTheory.MixedNashSupport

/-!
# Expected-cost and deviation-cost polynomials of a finite game

For finitely many players and finite action sets, use a variable for each player–action pair.
The current-profile polynomial is linear in each player's block separately. The polynomial for
unilaterally switching to a pure action omits the deviating player's block. At independent mixed
profiles the two polynomials evaluate to the current and deviating expected costs, respectively.

## References

* Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
  28(3) (2003), 424–432, §2 (mixed and pure-deviation expected payoffs) and §3, equation (4)
  (the opponents' probability product). Here the coefficients are costs rather than payoffs.
-/

public section

namespace MathlibExt.GameTheory.MixedNashExistence

open Convexity Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- **Expected-cost and deviation-cost polynomials of a finite game.** For finitely many players
with finite action sets `A`, real costs `c i s` on pure profiles, and one variable `X ⟨j, b⟩`
per player–action pair, `costPolynomial c i none` sums `c i s` times `∏ j, X ⟨j, s j⟩`
over all pure profiles `s`. With `some a`, it sums over the profiles with `s i = a`, omitting
player `i` from the product. The empty sum is zero and the empty product is one; no nonemptiness
assumption on the action sets is required. The coefficients are costs themselves, not their
negatives. See Ruchira S. Datta, *Universality of Nash Equilibria* (2003), §2 and §3, equation (4),
for the corresponding payoff formulas. -/
noncomputable def costPolynomial (c : ι → (∀ j, A j) → ℝ) (i : ι) (deviation : Option (A i)) :
    MvPolynomial (Σ j, A j) ℝ := by
  classical
  exact match deviation with
  | none => ∑ s : (∀ j, A j), C (c i s) * ∏ j, X ⟨j, s j⟩
  | some a => ∑ s ∈ univ.filter (fun s : (∀ j, A j) => s i = a),
      C (c i s) * ∏ j ∈ univ.erase i, X ⟨j, s j⟩

omit [∀ i, Fintype (A i)] in
private theorem fst_ne_of_mem_vars_cost_sum (c : ι → (∀ k, A k) → ℝ) (i j : ι)
    (t : Finset (∀ k, A k)) {v : Σ k, A k}
    (hv : v ∈ (∑ s ∈ t, C (c i s) * ∏ k ∈ univ.erase j, X (Sigma.mk k (s k))).vars) :
    v.1 ≠ j := by
  classical
  obtain ⟨s, _, hs⟩ := mem_biUnion.mp (vars_sum_subset _ _ hv)
  have hp := vars_mul _ _ hs
  rw [vars_C, empty_union] at hp
  obtain ⟨k, hk, hvk⟩ := mem_biUnion.mp (vars_prod _ hp)
  rw [vars_X, mem_singleton] at hvk
  exact hvk.symm ▸ ne_of_mem_erase hk

/-- **The deviation polynomial omits the deviator's block.** In a finite game with real costs,
any variable occurring in the polynomial for player `i` switching to action `a` belongs to a
player other than `i`. -/
theorem fst_ne_of_mem_vars_costPolynomial_some (c : ι → (∀ j, A j) → ℝ) (i : ι) (a : A i)
    {v : Σ j, A j} (hv : v ∈ (costPolynomial c i (some a)).vars) : v.1 ≠ i := by
  classical
  unfold costPolynomial at hv
  exact fst_ne_of_mem_vars_cost_sum c i i _ hv

/-- **The expected-cost polynomial is block-linear.** In a finite game with real costs, for each
player `j` the current-profile polynomial of player `i` is a sum of terms `X ⟨j, b⟩ * q b`,
one per action `b` of `j`, where none of the coefficient polynomials `q b` uses `j`'s variables.
In particular it is affine in the block of `j`. -/
theorem costPolynomial_none_block_linear (c : ι → (∀ j, A j) → ℝ) (i j : ι) :
    ∃ q : A j → MvPolynomial (Σ k, A k) ℝ,
      (∀ b : A j, ∀ v ∈ (q b).vars, v.1 ≠ j) ∧
        costPolynomial c i none = ∑ b : A j, X ⟨j, b⟩ * q b := by
  classical
  refine ⟨fun b => ∑ s ∈ univ.filter (fun s : (∀ k, A k) => s j = b),
    C (c i s) * ∏ k ∈ univ.erase j, X (Sigma.mk k (s k)),
    fun b v hv => fst_ne_of_mem_vars_cost_sum c i j _ hv, ?_⟩
  unfold costPolynomial
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun s : (∀ k, A k) => s j) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [← (mem_filter.mp hs).2, ← mul_prod_erase univ (fun k => X (Sigma.mk k (s k))) (mem_univ j)]
  ac_rfl

/-- **Evaluate the current-profile polynomial at arbitrary weights.** In a finite game with
real costs, substituting real weights `x` gives the sum over all pure profiles of the cost to
player `i` times the product of the chosen weights. The weights need not be probabilities. -/
theorem eval_costPolynomial_none_eq_sum (c : ι → (∀ j, A j) → ℝ) (x : ∀ j, A j → ℝ) (i : ι) :
    eval (fun v => x v.1 v.2) (costPolynomial c i none) =
      ∑ s : (∀ j, A j), c i s * ∏ j, x j (s j) := by
  simp only [costPolynomial, eval_sum, eval_mul, eval_C, eval_prod, eval_X]

open scoped Classical in
/-- **Evaluate the pure-deviation polynomial at arbitrary weights.** In a finite game with real
costs, substituting real weights `x` into the polynomial for `i` switching to `a` gives the sum
over profiles with `s i = a` of the cost to `i` times the product of the chosen weights of the
other players. There is no sign or normalization condition on `x`. -/
theorem eval_costPolynomial_some_eq_sum (c : ι → (∀ j, A j) → ℝ) (x : ∀ j, A j → ℝ)
    (i : ι) (a : A i) : eval (fun v => x v.1 v.2) (costPolynomial c i (some a)) =
      ∑ s ∈ univ.filter (fun s : (∀ j, A j) => s i = a), c i s * ∏ j ∈ univ.erase i, x j (s j) := by
  simp only [costPolynomial, eval_sum, eval_mul, eval_C, eval_prod, eval_X]

/-- **An empty action set makes the cost polynomials zero.** In a finite game with real costs,
if some player's action set `A j` is empty, every current-profile or pure-deviation cost
polynomial for any selected player is the zero polynomial. -/
theorem costPolynomial_eq_zero_of_isEmpty (c : ι → (∀ j, A j) → ℝ) (j : ι) [IsEmpty (A j)]
    (i : ι) (deviation : Option (A i)) : costPolynomial c i deviation = 0 := by
  let _ : IsEmpty (∀ k, A k) := ⟨fun s => isEmptyElim (s j)⟩
  cases deviation <;> simp [costPolynomial]

/-- **Evaluate the expected-cost polynomial on a mixed profile.** In a finite game with real
costs, substituting the weights of the independent standard-simplex strategies `σ` into the
current-profile polynomial gives the expected value of the numerical costs `c` for player `i`. -/
theorem eval_costPolynomial_none (c : ι → (∀ j, A j) → ℝ) (σ : ∀ j, StdSimplex ℝ (A j))
    (i : ι) : eval (fun v => (σ v.1).weights v.2) (costPolynomial c i none) =
      expectedPayoff c σ i := by
  rw [eval_costPolynomial_none_eq_sum c (fun j a => (σ j).weights a)]
  exact sum_congr rfl fun s _ => mul_comm (c i s) _

/-- **Evaluate the pure-deviation polynomial on a mixed profile.** In a finite game with real
costs, substituting the weights of the independent standard-simplex strategies `σ` into the
polynomial for `i` switching to `a` gives the expected cost when `i` plays the point mass at
`a` and the other players keep their strategies from `σ`. -/
theorem eval_costPolynomial_some (c : ι → (∀ j, A j) → ℝ) (σ : ∀ j, StdSimplex ℝ (A j))
    (i : ι) (a : A i) : eval (fun v => (σ v.1).weights v.2) (costPolynomial c i (some a)) =
      pureExpectedPayoff c σ i a := by
  classical
  rw [eval_costPolynomial_some_eq_sum c (fun j b => (σ j).weights b), sum_filter]
  simp only [pureExpectedPayoff, expectedPayoff]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_prod_erase univ (fun j => (Function.update σ i (StdSimplex.single a) j).weights (s j))
    (mem_univ i), Function.update_self]
  have hprod : (∏ j ∈ univ.erase i, (Function.update σ i (StdSimplex.single a) j).weights (s j)) =
      ∏ j ∈ univ.erase i, (σ j).weights (s j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hprod, StdSimplex.weights_single]
  by_cases h : s i = a
  · simp [h, mul_comm]
  · simp [h, Finsupp.single_eq_of_ne h]

/-- **Cost comparisons characterize mixed Nash equilibrium.** For finitely many players with
finite action sets and real costs, a profile of independent standard-simplex strategies `σ` is a
mixed Nash equilibrium for the payoffs `-c` if and only if at `σ` every player's current-profile
cost polynomial is at most each of that player's pure-deviation cost polynomials. -/
theorem isMixedNash_neg_iff_costPolynomial_le (c : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, StdSimplex ℝ (A j)) :
    IsMixedNash (fun i s => -c i s) σ ↔ ∀ i (a : A i),
      eval (fun v => (σ v.1).weights v.2) (costPolynomial c i none) ≤
        eval (fun v => (σ v.1).weights v.2) (costPolynomial c i (some a)) := by
  simp only [isMixedNash_iff_forall_pureExpectedPayoff_le, pureExpectedPayoff_neg,
    expectedPayoff_neg, neg_le_neg_iff, eval_costPolynomial_none, eval_costPolynomial_some]

end MathlibExt.GameTheory.MixedNashExistence
