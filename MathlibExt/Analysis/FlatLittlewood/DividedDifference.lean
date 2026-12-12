/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FlatLittlewood.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The divided-difference mean value theorem

We prove `DividedDifferenceStatement`: if $f$ is $C^k$ and $y_0 < \dots < y_k$, then
$f^{(k)}(\xi) = k! \sum_i f(y_i) / \prod_{j \ne i} (y_i - y_j)$ for some $\xi \in [y_0, y_k]$.

The proof subtracts from $f$ its Lagrange interpolation polynomial $p$ at the nodes, whose
$k$-th derivative is the constant $k!$ times the right-hand sum, and applies the iterated Rolle
theorem `exists_iteratedDeriv_eq_zero_of_strictMono` to $f - p$, which vanishes at the nodes.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Polynomial

/-- **Iterated Rolle theorem.** If $f : \mathbb{R} \to \mathbb{R}$ is $C^n$ and vanishes at
$x_0 < \dots < x_n$, then $f^{(n)}(\xi) = 0$ for some $\xi \in [x_0, x_n]$. -/
theorem exists_iteratedDeriv_eq_zero_of_strictMono {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (hfx : ∀ i, f (x i) = 0) :
    ∃ ξ ∈ Set.Icc (x 0) (x (Fin.last n)), iteratedDeriv n f ξ = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0, ⟨le_rfl, hx.monotone (by simp)⟩, by simpa using hfx 0⟩
  | succ n ih =>
    have hf' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
    obtain ⟨hdiff, -, hderiv⟩ := contDiff_succ_iff_deriv.mp hf'
    have hrolle : ∀ i : Fin (n + 1),
        ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv f c = 0 := fun i =>
      exists_deriv_eq_zero (hx Fin.castSucc_lt_succ) hdiff.continuous.continuousOn
        (by rw [hfx, hfx])
    choose z hz hz0 using hrolle
    have hzmono : StrictMono z := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      calc z i.castSucc < x i.castSucc.succ := (hz _).2
        _ = x i.succ.castSucc := congrArg x (Fin.ext rfl)
        _ < z i.succ := (hz _).1
    obtain ⟨ξ, hξ, hξ0⟩ := ih hderiv hzmono hz0
    have h0 : x (Fin.castSucc (0 : Fin (n + 1))) = x 0 := by simp
    have hl : x (Fin.last n).succ = x (Fin.last (n + 1)) := by simp
    refine ⟨ξ, ⟨?_, ?_⟩, by rwa [iteratedDeriv_succ']⟩
    · rw [← h0]
      exact (hz 0).1.le.trans hξ.1
    · rw [← hl]
      exact hξ.2.trans (hz (Fin.last n)).2.le

/-- The Lagrange interpolation polynomial of `f` at the nodes `y`, written as
$\sum_i \frac{f(y_i)}{\prod_{j \ne i} (y_i - y_j)} \prod_{j \ne i} (X - y_j)$. -/
private noncomputable def interp (k : ℕ) (f : ℝ → ℝ) (y : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ i, C (f (y i) / ∏ j ∈ Finset.univ.erase i, (y i - y j)) *
    ∏ j ∈ Finset.univ.erase i, (X - C (y j))

private lemma monic_prod_erase (k : ℕ) (y : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    (∏ j ∈ Finset.univ.erase i, (X - C (y j))).Monic :=
  monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (y j)

private lemma natDegree_prod_erase (k : ℕ) (y : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    (∏ j ∈ Finset.univ.erase i, (X - C (y j))).natDegree = k := by
  rw [natDegree_prod_of_monic (h := fun j _ => monic_X_sub_C (y j))]
  simp

private lemma eval_interp (k : ℕ) (f : ℝ → ℝ) {y : Fin (k + 1) → ℝ}
    (hy : Function.Injective y) (m : Fin (k + 1)) : (interp k f y).eval (y m) = f (y m) := by
  simp only [interp, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single m]
  · have hne : ∏ j ∈ Finset.univ.erase m, (y m - y j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (hy.ne (Finset.ne_of_mem_erase hj).symm)
    exact div_mul_cancel₀ _ hne
  · intro i _ him
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm him, Finset.mem_univ m⟩) (sub_self _))
  · intro h
    exact absurd (Finset.mem_univ m) h

private lemma natDegree_interp_le (k : ℕ) (f : ℝ → ℝ) (y : Fin (k + 1) → ℝ) :
    (interp k f y).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_prod_erase k y i).le

private lemma coeff_interp (k : ℕ) (f : ℝ → ℝ) (y : Fin (k + 1) → ℝ) :
    (interp k f y).coeff k = ∑ i, f (y i) / ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
  simp only [interp, finsetSum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (monic_prod_erase k y i).coeff_natDegree
  rw [natDegree_prod_erase k y i] at h
  rw [h, mul_one]

private lemma iteratedDeriv_eval (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun x => p.eval x) = fun x => (derivative p).eval x from
        funext fun x => Polynomial.deriv p, ih, Function.iterate_succ_apply]

private lemma iterate_derivative_of_natDegree_le {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    derivative^[k] p = C ((k.factorial : ℝ) * p.coeff k) := by
  ext m
  rw [coeff_iterate_derivative, coeff_C]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.descFactorial_self, nsmul_eq_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    simp [hm.ne']

/-- **Divided-difference mean value theorem.** If $f$ is $k$ times continuously differentiable
and $y_0 < \dots < y_k$, then for some $\xi \in [y_0, y_k]$,
$f^{(k)}(\xi) = k! \sum_i f(y_i) / \prod_{j \ne i} (y_i - y_j)$. -/
theorem dividedDifference : DividedDifferenceStatement := by
  intro k f hf y hy
  have hpc : ContDiff ℝ k (fun x => (interp k f y).eval x) := by
    simpa [coe_aeval_eq_eval] using (interp k f y).contDiff_aeval (𝕜 := ℝ) k
  have hzero : ∀ i, (f - fun x => (interp k f y).eval x) (y i) = 0 := fun i => by
    simp [eval_interp k f hy.injective i]
  obtain ⟨ξ, hξ, h0⟩ := exists_iteratedDeriv_eq_zero_of_strictMono (hf.sub hpc) hy hzero
  refine ⟨ξ, hξ, ?_⟩
  change iteratedDeriv k (f - fun x => (interp k f y).eval x) ξ = 0 at h0
  rw [iteratedDeriv_sub hf.contDiffAt hpc.contDiffAt, iteratedDeriv_eval,
    iterate_derivative_of_natDegree_le (natDegree_interp_le k f y), coeff_interp] at h0
  simp only [eval_C] at h0
  linarith

end MathlibExt.Analysis.FlatLittlewood
