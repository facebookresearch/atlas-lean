/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Hensel lifting for restricted p-adic power series

Polynomial truncations have roots in the same Hensel ball from some index onward.
Compactness supplies a limiting root. The quadratic Taylor remainder and the derivative
Lipschitz estimate pass to the limit and give its distance and uniqueness.

## References

* Keith Conrad, *Hensel's lemma*, Lemma 8.1 and Theorem 8.2, pp. 15–16,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf>.
-/

namespace MathlibExt.NumberTheory

open Filter Finset Polynomial
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

private lemma normSame {x y : ℤ_[p]} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have H := PadicInt.norm_add_eq_max_of_ne h.ne
  rw [sub_add_cancel,max_eq_right h.le] at H; exact H

private lemma taylorBound (f : ℤ_[p][X]) (x y : ℤ_[p]) :
    ‖f.eval y-f.eval x-f.derivative.eval x*(y-x)‖ ≤ ‖y-x‖^2 := by
  obtain ⟨q,hq⟩ := f.binomExpansion x (y-x)
  rw [add_sub_cancel] at hq
  have E : f.eval y-f.eval x-f.derivative.eval x*(y-x)=q*(y-x)^2 := by linear_combination hq
  rw [E,norm_mul,norm_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (PadicInt.norm_le_one q)

private lemma limitHensel (P : ℕ → ℤ_[p][X]) (F D : ℤ_[p] → ℤ_[p])
    (hP : ∀ x, Tendsto (fun n ↦ (P n).eval x) atTop (𝓝 (F x)))
    (hD : ∀ x, Tendsto (fun n ↦ (P n).derivative.eval x) atTop (𝓝 (D x)))
    (a : ℤ_[p]) (H : ‖F a‖ < ‖D a‖ ^ 2) :
    ∃ z, F z=0 ∧ ‖z-a‖<‖D a‖ ∧ ‖z-a‖=‖F a‖/‖D a‖ ∧ ‖D z‖=‖D a‖ ∧
      ∀ y, F y=0 → ‖y-a‖<‖D a‖ → y=z := by
  have pos : 0<‖D a‖ := by have := norm_nonneg (F a); by_contra! h; nlinarith [norm_nonneg (D a)]
  have der (x y : ℤ_[p]) : ‖D y-D x‖ ≤ ‖y-x‖ := by
    apply le_of_tendsto (((hD y).sub (hD x)).norm)
    exact Eventually.of_forall fun n ↦ by simpa using padic_polynomial_dist (P n).derivative y x
  have taylor (x y : ℤ_[p]) : ‖F y-F x-D x*(y-x)‖ ≤ ‖y-x‖^2 := by
    apply le_of_tendsto ((((hP y).sub (hP x)).sub ((hD x).mul tendsto_const_nhds)).norm)
    exact Eventually.of_forall fun n ↦ taylorBound (P n) x y
  have distEq (x y : ℤ_[p]) (lt : ‖y-x‖<‖D x‖) : ‖F y-F x‖=‖D x‖*‖y-x‖ := by
    by_cases eq : y=x
    · simp [eq]
    rw [← norm_mul]; apply normSame
    exact (taylor x y).trans_lt (by
      rw [norm_mul,sq]; gcongr; exact norm_pos_iff.mpr (sub_ne_zero.mpr eq))
  have same : ∀ᶠ n in atTop, ‖(P n).derivative.eval a‖=‖D a‖ := by
    filter_upwards [(Metric.tendsto_nhds.mp (hD a) _ pos)] with n hn using
      normSame (by simpa [dist_eq_norm] using hn)
  have good : ∀ᶠ n in atTop, ‖(P n).eval a‖<‖(P n).derivative.eval a‖^2 ∧
      ‖(P n).derivative.eval a‖=‖D a‖ := by
    filter_upwards [same,((hP a).norm.eventually_lt_const H)] with n hn hl
    exact ⟨hn ▸ hl, hn⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp good
  have roots (n : ℕ) : ∃ z : ℤ_[p], (P (n+N)).eval z=0 ∧ ‖z-a‖<‖D a‖ := by
    obtain ⟨h1,h2⟩ := hN (n+N) (by omega)
    obtain ⟨z,he,hl,_⟩ := hensels_lemma (F := P (n+N)) (a := a) (by simpa using h1)
    exact ⟨z,by simpa using he,by simpa [h2] using hl⟩
  choose r hr near using roots
  obtain ⟨z,φ,hφ,hz⟩ := CompactSpace.tendsto_subseq r
  have hidx : Tendsto (fun j ↦ φ j+N) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_add_right ..) hφ.tendsto_atTop
  have zero : F z=0 := by
    have e (j : ℕ) : ‖(P (φ j+N)).eval z‖ ≤ ‖r (φ j)-z‖ := by
      have T := padic_polynomial_dist (P (φ j+N)) (r (φ j)) z
      simpa [hr,Polynomial.aeval_def] using T
    have := le_of_tendsto_of_tendsto (((hP z).comp hidx).norm) ((hz.sub tendsto_const_nhds).norm)
      (Eventually.of_forall e)
    simpa using this
  have inside : ‖z-a‖<‖D a‖ := by
    obtain ⟨j,hj⟩ := ((Metric.tendsto_nhds.mp hz _ pos)).exists
    have h := PadicInt.nonarchimedean (z-r (φ j)) (r (φ j)-a)
    rw [sub_add_sub_cancel] at h; apply h.trans_lt; apply max_lt _ (near _)
    simpa [dist_eq_norm,norm_sub_rev] using hj
  have dz := normSame ((der a z).trans_lt inside)
  refine ⟨z,zero,inside,?_,dz,?_⟩
  · apply (eq_div_iff pos.ne').mpr; have e := distEq a z inside
    rw [zero,zero_sub,norm_neg] at e; linarith
  · intro y hy ly
    have yz := PadicInt.nonarchimedean (y-a) (a-z); rw [sub_add_sub_cancel,norm_sub_rev a z] at yz
    have h := distEq z y (dz ▸ yz.trans_lt (max_lt ly inside))
    rw [hy,zero,sub_self,norm_zero,dz] at h
    have := (mul_eq_zero.mp h.symm).resolve_left pos.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- **Quantitative Hensel lifting for restricted p-adic power series.**
Let the coefficients $c_n$ in $\mathbb Z_p$ tend to zero, so the series $F$ and its formal
derivative $D$ converge throughout $\mathbb Z_p$. If $|F(a)|_p<|D(a)|_p^2$, there is exactly
one zero $z$ in $|z-a|_p<|D(a)|_p$. Its distance is $|F(a)|_p/|D(a)|_p$, and
$|D(z)|_p=|D(a)|_p$.

Source: Keith Conrad, *Hensel's lemma*, Theorem 8.2, p. 16,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf>. Unlike the polynomial version of Hensel's lemma, this result treats genuinely infinite restricted power series. The proof
using compactness of polynomial lifts is derived here. -/
public theorem restricted_series_hensel (p : ℕ) [Fact p.Prime] (c : ℕ → ℤ_[p])
    (hc : Tendsto c atTop (𝓝 0)) (a : ℤ_[p]) :
    let F (x : ℤ_[p]) := ∑' n, c n * x ^ n
    let D (x : ℤ_[p]) := ∑' n : ℕ, c n * n * x ^ (n - 1)
    ‖F a‖ < ‖D a‖ ^ 2 → ∃ z : ℤ_[p], F z = 0 ∧ ‖z - a‖ < ‖D a‖ ∧
      ‖z - a‖ = ‖F a‖ / ‖D a‖ ∧ ‖D z‖ = ‖D a‖ ∧ ∀ y, F y = 0 → ‖y - a‖ < ‖D a‖ → y = z := by
  intro F D h
  let P (n : ℕ) : ℤ_[p][X] := ∑ j ∈ range n, monomial j (c j)
  have summ (v : ℕ → ℤ_[p]) : Summable fun n ↦ c n*v n := by
    apply (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr
    rw [Nat.cofinite_eq_atTop]; apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hc.norm)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  apply limitHensel P F D _ _ a h
  · intro x; simpa [P,F,eval_finsetSum] using (summ (fun n ↦ x^n)).hasSum.tendsto_sum_nat
  · intro x; simpa [P,D,eval_finsetSum,derivative_sum,derivative_monomial,
      mul_assoc,mul_comm,mul_left_comm] using
      (summ (fun n ↦ (n:ℤ_[p])*x^(n-1))).hasSum.tendsto_sum_nat

end MathlibExt.NumberTheory
