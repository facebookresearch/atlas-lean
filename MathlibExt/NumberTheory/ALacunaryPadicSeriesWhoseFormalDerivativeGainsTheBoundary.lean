/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic

/-! # A larger convergence disc for a termwise derivative -/

namespace MetaMathlibExt
open Filter Topology
variable {p : ℕ} [Fact p.Prime]
private noncomputable abbrev F (x : ℚ_[p]) (k : ℕ) := x^(p^k)
private noncomputable abbrev D (x : ℚ_[p]) (k : ℕ) := (p:ℚ_[p])^k*x^(p^k-1)
private lemma orig (x : ℚ_[p]) : Summable (F x) ↔ ‖x‖<1 := by
  constructor
  · intro S; by_contra! H
    obtain ⟨n,N⟩ := (S.tendsto_atTop_zero.norm.eventually_lt_const (by simp : ‖(0:ℚ_[p])‖<1)).exists
    exact (not_lt_of_ge (one_le_pow₀ H)) (by simpa only [F,norm_pow] using N)
  · intro H; exact (summable_geometric_of_norm_lt_one H).comp_injective
      (Nat.pow_right_injective (Fact.out : p.Prime).two_le)
private lemma dnorm (x : ℚ_[p]) (k : ℕ) : ‖D x k‖=(p:ℝ)⁻¹^k*‖x‖^(p^k-1) := by
  rw [D,norm_mul,norm_pow,norm_pow,Padic.norm_p]
private lemma closed (x : ℚ_[p]) : Summable (D x) ↔ ‖x‖≤1 := by
  have H : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have T : 0<(p:ℝ) := by linarith
  constructor
  · intro S; by_contra! N
    have ne : x≠0 := fun h ↦ by rw [h,norm_zero] at N; linarith
    have v := Padic.norm_eq_zpow_neg_valuation ne
    have neg : 0 < -x.valuation := by
      by_contra! h; exact (not_lt_of_ge (v ▸ zpow_le_one_of_nonpos₀ H.le h)) N
    have big : (p:ℝ)≤‖x‖ := by
      rw [v]; simpa only [zpow_one] using
        zpow_le_zpow_right₀ H.le (show (1:ℤ) ≤ -x.valuation by omega)
    obtain ⟨n,L⟩ := (S.tendsto_atTop_zero.norm.eventually_lt_const (by simp : ‖(0:ℚ_[p])‖<1)).exists
    have le : n≤p^n-1 := by have := Nat.lt_pow_self (n:=n) (Fact.out : p.Prime).one_lt; omega
    have E : (p:ℝ)^n ≤ ‖x‖^(p^n-1) :=
      (pow_le_pow_left₀ T.le big _).trans (pow_le_pow_right₀ N.le le)
    rw [dnorm,inv_pow,← div_eq_inv_mul] at L
    exact (not_lt_of_ge ((one_le_div₀ (pow_pos T _)).mpr E)) L
  · intro h; rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr T.le) (inv_lt_one_of_one_lt₀ H))
    apply Eventually.of_forall; intro k; rw [dnorm]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h)
private lemma remainder (x y : ℚ_[p]) (X : ‖x‖ ≤ 1) (Y : ‖y‖ ≤ 1) (n : ℕ) :
    ‖y^n-x^n-(y-x)*((n:ℚ_[p])*x^(n-1))‖≤‖y-x‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      let d := y-x
      have E : y^(n+2)-x^(n+2)-d*((n+2:ℕ)*x^(n+1)) =
          y*(y^(n+1)-x^(n+1)-d*((n+1:ℕ)*x^n))+d^2*((n+1:ℕ)*x^n) := by
        dsimp [d]; push_cast; ring
      change ‖y^(n+2)-x^(n+2)-d*((n+2:ℕ)*x^(n+1))‖≤‖d‖^2
      rw [E]; apply (IsUltrametricDist.norm_add_le_max _ _).trans; apply max_le
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) Y).trans ih
      · rw [norm_mul,norm_pow]; apply mul_le_of_le_one_right (sq_nonneg _); rw [norm_mul,norm_pow]
        apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) X))
        exact_mod_cast Padic.norm_int_le_one (p:=p) ((n+1:ℕ):ℤ)
private lemma different (x : ℚ_[p]) (h : ‖x‖ < 1) :
    HasDerivAt (fun y : ℚ_[p] ↦ ∑' k, F y k) (∑' k, D x k) x := by
  rw [hasDerivAt_iff_tendsto]; refine squeeze_zero' (g:=fun y ↦ ‖y-x‖)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
    (by have t : Continuous (fun y : ℚ_[p] ↦ ‖y-x‖) := by fun_prop
        simpa only [sub_self,norm_zero] using t.tendsto x)
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const h] with y Y
  have S := (((orig y).mpr Y).hasSum.sub ((orig x).mpr h).hasSum).sub
    (((closed x).mpr h.le).hasSum.mul_left (y-x))
  have R := (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun k ↦
    (show ‖F y k-F x k-(y-x)*D x k‖≤‖y-x‖^2 by
      simpa only [F,D,Nat.cast_pow] using remainder x y h.le Y.le (p^k)))
  rw [S.tsum_eq] at R; change ‖y-x‖⁻¹*‖_‖≤‖y-x‖
  by_cases eq : y=x
  · simp [eq]
  · have pos := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
    rw [← div_eq_inv_mul,div_le_iff₀ pos,← sq]; exact R

/-- **The derivative of a lacunary series gains the boundary of the p-adic unit ball.**
Over $\mathbb Q_p$, the series $\sum_k x^{p^k}$ converges exactly for $|x|<1$, while its formal
derivative $\sum_k p^kx^{p^k-1}$ converges exactly for $|x|\le1$ and is the derivative inside the
open ball. At a boundary point the original terms have norm $1$ and the differentiated terms have
norm $p^{-k}$; at $x=1$ the derivative series sums to $1/(1-p)$.

Source: K. Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
Remark 5.7, p. 19 (the two discs of convergence); Theorem 5.3, p. 17 (on the disc of
convergence the derivative is the termwise derivative); §3, p. 10, with Example 3.9, p. 11 (on
$|x|=R$ the terms have absolute value $|a_n|R^n$, and $|p^k|_p=p^{-k}$); Example 2.7, p. 5
($\sum_{m\ge0}p^m=1/(1-p)$ in $\mathbb Q_p$). -/
public theorem a_lacunary_padic_series_whose_formal_derivative_gains_the_boundary (p : ℕ)
    [Fact p.Prime] :
    (∀ x : ℚ_[p], (Summable (fun k : ℕ ↦ x^(p^k)) ↔ ‖x‖<1) ∧
      (Summable (fun k : ℕ ↦ (p:ℚ_[p])^k*x^(p^k-1)) ↔ ‖x‖≤1) ∧
      (‖x‖<1 → HasDerivAt (fun y : ℚ_[p] ↦ ∑' k : ℕ, y^(p^k))
        (∑' k : ℕ, (p:ℚ_[p])^k*x^(p^k-1)) x) ∧
      (‖x‖=1 → ∀ k : ℕ, ‖x^(p^k)‖=1 ∧ ‖(p:ℚ_[p])^k*x^(p^k-1)‖=(p:ℝ)⁻¹^k)) ∧
    HasSum (fun k : ℕ ↦ (p:ℚ_[p])^k*(1:ℚ_[p])^(p^k-1)) (1/(1-p)) := by
  refine ⟨fun x ↦ ⟨orig x,closed x,different x,fun h k ↦ ⟨by simp [norm_pow,h],?_⟩⟩,?_⟩
  · change ‖D x k‖=_; rw [dnorm,h,one_pow,mul_one]
  · simpa [one_div] using hasSum_geometric_of_norm_lt_one (ξ:=(p:ℚ_[p])) (by
      rw [Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))

end MetaMathlibExt
