/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Logic.Equiv.Prod
import MathlibExt.GameTheory.ExpectedCostPolynomials
import MathlibExt.GameTheory.MixedPayoffComputations

/-! Concrete evaluations of the cost polynomials and a one-player boundary case. -/

open Convexity MathlibExt.GameTheory.MixedNashExistence MvPolynomial

private def table (_ : Bool) (s : Bool → Bool) : ℝ :=
  if s false then (if s true then 19 else 11) else (if s true then 7 else 2)

private def actions (a b j : Bool) : Bool := if j then b else a

private theorem sum_bool_profiles (f : (Bool → Bool) → ℝ) :
    ∑ s, f s = (f (actions true true) + f (actions true false)) +
      (f (actions false true) + f (actions false false)) := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.univ_bool, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    Finset.sum_singleton]
  rfl

private def unnormalized (j a : Bool) : ℝ :=
  if j then (if a then 5 else 4) else (if a then -3 else 2)

-- The blocks (2, -3) and (4, 5) have sums -1 and 9. Enumerate the four monomials:
-- 2·2·4 + 7·2·5 - 11·3·4 - 19·3·5 = -331.
example : eval (fun v => unnormalized v.1 v.2) (costPolynomial table false none) = -331 := by
  rw [eval_costPolynomial_none_eq_sum table unnormalized, sum_bool_profiles]
  norm_num [table, actions, unnormalized, Fintype.univ_bool,
    Finset.prod_insert (by decide : true ∉ ({false} : Finset Bool))]

-- Only the row for action true remains: 11·4 + 19·5 = 139. Neither term uses (2, -3).
example : eval (fun v => unnormalized v.1 v.2)
    (costPolynomial table false (some true)) = 139 := by
  classical
  rw [eval_costPolynomial_some_eq_sum table unnormalized, Finset.sum_filter, sum_bool_profiles]
  rw [show (Finset.univ : Finset Bool).erase false = {true} by decide]
  norm_num [table, actions, unnormalized]

-- Even with nonzero cost data and an available deviation for player false, no pure profile
-- exists because player true has no actions. Both polynomials are zero, not just one evaluation.
private def withEmpty (j : Bool) : Type := if j then Empty else Unit

private instance (j : Bool) : Fintype (withEmpty j) := by
  cases j
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype Empty)

private def emptyTable (_ : Bool) (_ : ∀ j, withEmpty j) : ℝ := 13

example : costPolynomial emptyTable false none = 0 ∧
    costPolynomial emptyTable false (some (show withEmpty false from ())) = 0 := by
  let _ : IsEmpty (withEmpty true) := inferInstanceAs (IsEmpty Empty)
  constructor <;> exact costPolynomial_eq_zero_of_isEmpty emptyTable true false _

private noncomputable def half : StdSimplex ℝ Bool :=
  StdSimplex.duple (s := 1 / 2) (t := 1 / 2) false true (by norm_num) (by norm_num) (by norm_num)

private noncomputable def row (a : Bool) (j : Bool) : StdSimplex ℝ Bool :=
  if j then half else StdSimplex.single a

private theorem payoff_row (a : Bool) :
    expectedPayoff table (row a) false = if a then 15 else 9 / 2 := by
  have h := expectedPayoff_update_eq_sum_update_single table
    (fun _ => StdSimplex.single a) false true half
  have hup (b : Bool) :
      Function.update (fun _ : Bool => StdSimplex.single (R := ℝ) a) true (StdSimplex.single b) =
        fun j => StdSimplex.single (if j then b else a) := by
    funext j
    cases j <;> simp [Function.update_of_ne]
  have hrow : Function.update (fun _ : Bool => StdSimplex.single a) true half = row a := by
    funext j
    cases j <;> simp [row, Function.update_of_ne]
  rw [hrow, Fintype.univ_bool, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    Finset.sum_singleton] at h
  simp only [hup, expectedPayoff_single] at h
  rw [h]
  cases a <;> norm_num [table, half, StdSimplex.weights_duple, Finsupp.single_apply]

private theorem update_half_false (a : Bool) :
    Function.update (fun _ : Bool => half) false (StdSimplex.single a) = row a := by
  funext j
  cases j <;> simp [row, Function.update_of_ne]

-- The pure profile (false, true) selects the top-right entry, 7.
example : eval (fun v => (StdSimplex.single (R := ℝ) v.1).weights v.2)
    (costPolynomial table false none) = 7 := by
  rw [eval_costPolynomial_none, expectedPayoff_single]
  norm_num [table]

-- The midpoint in each block gives (2 + 7 + 11 + 19) / 4.
example : eval (fun v => half.weights v.2) (costPolynomial table false none) = 39 / 4 := by
  rw [eval_costPolynomial_none table (fun _ => half)]
  have h := expectedPayoff_update_eq_sum_update_single table (fun _ => half) false false half
  rw [Function.update_eq_self] at h
  simp_rw [update_half_false, payoff_row] at h
  rw [h, Fintype.univ_bool, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    Finset.sum_singleton]
  norm_num [half, StdSimplex.weights_duple, Finsupp.single_apply]

-- With the opponent uniform, switching to true gives (11 + 19) / 2 regardless of own mix.
example (τ : StdSimplex ℝ Bool) :
    eval (fun v => (Function.update (fun _ : Bool => half) false τ v.1).weights v.2)
      (costPolynomial table false (some true)) = 15 := by
  rw [eval_costPolynomial_some, pureExpectedPayoff_update]
  have h := expectedPayoff_update_eq_sum table (fun _ => half) false (StdSimplex.single true)
  rw [update_half_false, payoff_row] at h
  simpa [Fintype.univ_bool, StdSimplex.weights_single, Finsupp.single_apply] using h.symm

-- With the other block uniform, the signed weights (2, -1) give 2 · (9/2) - 15.
example : eval (fun v : Σ _ : Bool, Bool => if v.1 then 1 / 2 else if v.2 then -1 else 2)
    (costPolynomial table false none) = -6 := by
  obtain ⟨q, hvars, hpoly⟩ := costPolynomial_none_block_linear table false false
  let x : (Σ _ : Bool, Bool) → ℝ := fun v => if v.1 then 1 / 2 else if v.2 then -1 else 2
  change eval x (costPolynomial table false none) = -6
  have hq (a : Bool) : eval x (q a) = if a then 15 else 9 / 2 := by
    have hagree : eval x (q a) = eval (fun v => (row a v.1).weights v.2) (q a) := by
      apply eval₂Hom_congr' rfl ?_ rfl
      intro v hv _
      have h := hvars a v hv
      cases hv1 : v.1
      · exact (h hv1).elim
      · have hw (b : Bool) : half.weights b = 1 / 2 := by
          cases b <;> norm_num [half, StdSimplex.weights_duple, Finsupp.single_apply]
        simp [x, row, hv1, hw]
    have he := eval_costPolynomial_none table (row a) false
    rw [payoff_row, hpoly, eval_sum, Fintype.univ_bool,
      Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton] at he
    rw [hagree]
    cases a <;> simpa [eval_mul, row, StdSimplex.weights_single, Finsupp.single_apply] using he
  rw [hpoly, eval_sum, Fintype.univ_bool,
    Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
  norm_num [eval_mul, hq, x]

-- A single player leaves an empty product of opponents' weights. Its deviation polynomial
-- is the constant cost of the chosen action, not a multiple of its own weight.
private def solo (_ : Unit) (s : Unit → Bool) : ℝ := if s () then 13 else 3

private theorem solo_vars (a : Bool) : (costPolynomial solo () (some a)).vars = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  exact fst_ne_of_mem_vars_costPolynomial_some solo () a hv (Subsingleton.elim _ _)

private theorem solo_deviation (σ : Unit → StdSimplex ℝ Bool) (a : Bool) :
    pureExpectedPayoff solo σ () a = if a then 13 else 3 := by
  have h := expectedPayoff_update_eq_sum solo σ () (StdSimplex.single a)
  have hup : Function.update σ () (StdSimplex.single a) = fun _ => StdSimplex.single a := by
    funext j
    cases j
    simp
  rw [hup, expectedPayoff_single] at h
  cases a <;>
    simpa [solo, Fintype.univ_bool, StdSimplex.weights_single, Finsupp.single_apply] using h.symm

example : eval (fun _ : Σ _ : Unit, Bool => 0) (costPolynomial solo () (some true)) = 13 := by
  calc
    _ = eval (fun v => (StdSimplex.single (R := ℝ) false).weights v.2)
        (costPolynomial solo () (some true)) :=
      eval₂Hom_congr' rfl (by simp [solo_vars]) rfl
    _ = 13 := by
      rw [eval_costPolynomial_some solo (fun _ => StdSimplex.single false), solo_deviation]
      rfl

-- The cheaper action, false, gives a profitable deviation from the costly action, true.
example : ¬ IsMixedNash (fun i s => -solo i s) (fun _ => StdSimplex.single true) := by
  intro h
  let σ : Unit → StdSimplex ℝ Bool := fun _ => StdSimplex.single true
  have hle := (isMixedNash_neg_iff_costPolynomial_le solo σ).mp h () false
  rw [eval_costPolynomial_none solo σ, eval_costPolynomial_some solo σ, expectedPayoff_single,
    solo_deviation] at hle
  norm_num [solo] at hle
