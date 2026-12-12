/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial
open scoped BigOperators

/-- **Finite odds-shift readings identify the histogram of baseline risks.**
Fix a nonempty set of distinct positive candidate odds. At multiplier $t>0$ an atom
of odds $a$ has failure probability $1/(1+ta)$. A unit-mass histogram on $m$ such
candidates is identified by its mean failure readings at any $m-1$ or more distinct
positive multipliers. Candidates may carry zero mass, so they can be the union of two
proposed supports. The polynomial obtained by clearing the candidate denominators
isolates the mass at $a$ when evaluated at $-1/a$. No negative physical probe is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies bits with individual biases.
Identification of a finite distribution of baseline odds from standardized readings after common
odds shifts is proved here. -/
theorem odds_shift_histogram_inverse (S T : Finset ℝ) (non : S.Nonempty)
    (pa : ∀ a ∈ S, 0 < a) (pt : ∀ t ∈ T, 0 < t) (many : S.card ≤ T.card + 1)
    (w v : ℝ → ℝ) (mass : (∑ a ∈ S, w a) = ∑ a ∈ S, v a) :
    let lin := fun a : ℝ => 1+C a*X
    let P := fun u : ℝ → ℝ => ∑ a∈S,C (u a)*∏ b∈S.erase a,lin b
    let F := fun u : ℝ → ℝ => fun t => ∑ a∈S,u a/(1+t*a)
    (∀ a∈S,w a=(P w).eval (-1/a)/(∏ b∈S.erase a,(1-b/a))) ∧
      ((∀ t∈T,F w t=F v t) ↔ ∀ a∈S,w a=v a) := by
  classical
  intro lin P F
  have ev u t : (P u).eval t=∑ a∈S,u a*∏ b∈S.erase a,(1+t*b) := by
    dsimp only [P,lin]; simp [eval_finsetSum,eval_prod,mul_comm t]
  have atom u a (ha : a∈S) : u a=(P u).eval (-1/a)/(∏ b∈S.erase a,(1-b/a)) := by
    have nz b (hb : b∈S.erase a) : 1-b/a≠0 := by
      intro e; apply (ne_of_mem_erase hb)
      exact (div_eq_one_iff_eq (pa a ha).ne').mp (by linarith only [e])
    apply (eq_div_iff (prod_ne_zero_iff.mpr nz)).mpr
    rw [ev,sum_eq_single a]; · congr 1; apply prod_congr rfl; intro b _; ring
    · intro b hb ne; have mem : a∈S.erase b := mem_erase.mpr ⟨Ne.symm ne,ha⟩
      have z : 1+(-1/a)*a=0 := by rw [div_mul_cancel₀ _ (pa a ha).ne']; norm_num
      rw [prod_eq_zero mem z,mul_zero]
    · exact fun h => (h ha).elim
  have deg u : (P u).natDegree<S.card := by
    have card := Finset.card_pos.mpr non
    apply Nat.lt_of_le_of_lt (m := S.card-1) _ (by omega)
    apply natDegree_sum_le_of_forall_le
    intro i hi; apply (natDegree_C_mul_le ..).trans; apply (natDegree_prod_le ..).trans
    have one a : (lin a).natDegree≤1 := by
      dsimp only [lin]; apply (natDegree_add_le ..).trans
      apply max_le (by simp) (by simpa using natDegree_C_mul_le (a := a) (f := (X:ℝ[X])))
    exact (sum_le_sum (fun (b : ℝ) (_ : b∈S.erase i) => one b)).trans
      (by simp [card_erase_of_mem hi])
  refine ⟨atom w,⟨?_,fun eq t _ => sum_congr rfl (fun i hi => by rw [eq i hi])⟩⟩
  intro data
  have clear u t (nn : 0≤t) : (P u).eval t=F u t*(∏ b∈S,(1+t*b)) := by
    rw [ev]; dsimp only [F]; rw [sum_mul]; apply sum_congr rfl; intro i hi
    have nz : 0<1+t*i := by linarith only [mul_nonneg nn (pa i hi).le]
    rw [←mul_prod_erase S (fun b => 1+t*b) hi]; field_simp [nz.ne']
  have poly : P w=P v := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 T)
    · intro t ht; rcases mem_insert.mp ht with rfl|h
      · simp [ev,mass]
      · rw [clear w _ (pt t h).le,clear v _ (pt t h).le,data t h]
    · have no : 0∉T := fun h => (lt_irrefl (0:ℝ)) (pt _ h)
      rw [card_insert_of_notMem no]; exact (max_lt (deg w) (deg v)).trans_le many
  intro a ha; rw [atom w a ha,atom v a ha,poly]

end MathlibExt.Probability
