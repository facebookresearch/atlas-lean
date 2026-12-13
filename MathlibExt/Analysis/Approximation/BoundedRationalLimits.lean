/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-! # Pointwise limits of rational functions of bounded type -/

public section

open Set Filter Metric
open scoped Topology

namespace Polynomial

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma continuous_eval_ofFn (d : ℕ) (x : 𝕜) :
    Continuous (fun v : Fin (d + 1) → 𝕜 => (ofFn (d + 1) v).eval x) := by
  classical
  simp_rw [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

/-- **A polynomial identity for pointwise limits of bounded-type rational functions.** Let $S$
be an infinite subset of the real or complex numbers. Suppose $P_k/Q_k$ converges pointwise to
$f$ on $S$, where the polynomials $P_k,Q_k$ have degrees at most $m,n$, respectively, and every
$Q_k$ is nonzero at every point of $S$. Then there are polynomials $P,Q$ of degrees at most
$m,n$, respectively, with $Q$ not identically zero, such that $P(x)=f(x)Q(x)$ throughout $S$.

Source: proved here. -/
theorem exists_cross_of_tendsto_bounded_quotients {S : Set 𝕜} (hS : S.Infinite)
    {f : 𝕜 → 𝕜} {m n : ℕ} {p q : ℕ → 𝕜[X]} (hp : ∀ k, (p k).natDegree ≤ m)
    (hq : ∀ k, (q k).natDegree ≤ n) (hden : ∀ k, ∀ x ∈ S, (q k).eval x ≠ 0)
    (hlim : ∀ x ∈ S, Tendsto (fun k => (p k).eval x / (q k).eval x) atTop (𝓝 (f x))) :
    ∃ P Q : 𝕜[X], P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
      ∀ x ∈ S, P.eval x = f x * Q.eval x := by
  classical
  let V := (Fin (m + 1) → 𝕜) × (Fin (n + 1) → 𝕜)
  let w (k : ℕ) : V := (toFn _ (p k), toFn _ (q k))
  have hw (k : ℕ) : w k ≠ 0 := by
    obtain ⟨x, hx⟩ := hS.nonempty
    intro he
    have h := congrArg (fun v : V => (ofFn (n+1) v.2).eval x) he
    apply hden k x hx
    simpa [w, ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hq k))] using h
  -- Normalizing the pair, rather than just the denominator, keeps all coefficients bounded.
  let c (k : ℕ) : 𝕜 := ↑(‖w k‖⁻¹ : ℝ)
  let v (k : ℕ) : V := c k • w k
  have hs (k : ℕ) : v k ∈ sphere (0 : V) 1 := by
    simp [v, c, norm_smul, hw k]
  obtain ⟨z, hz, φ, hφ, hconv⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hs
  let P := ofFn (m+1) z.1
  let Q := ofFn (n+1) z.2
  have hc (x : 𝕜) (hx : x ∈ S) : P.eval x = f x * Q.eval x := by
    have h₁ := (((continuous_eval_ofFn m x).comp continuous_fst).tendsto z).comp hconv
    have h₂ := (((continuous_eval_ofFn n x).comp continuous_snd).tendsto z).comp hconv
    apply tendsto_nhds_unique_of_eventuallyEq h₁ (((hlim x hx).comp hφ.tendsto_atTop).mul h₂)
    apply Eventually.of_forall; intro k
    change (ofFn (m+1) (c (φ k) • toFn _ (p (φ k)))).eval x =
      (p (φ k)).eval x / (q (φ k)).eval x * (ofFn (n+1) (c (φ k) • toFn _ (q (φ k)))).eval x
    rw [map_smul, map_smul, ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hp _)),
      ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hq _)), eval_smul, eval_smul,
      smul_eq_mul, smul_eq_mul]
    field_simp [hden _ x hx]
  refine ⟨P, Q, Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _),
    Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _), ?_, hc⟩
  intro hQ
  have hP : P = 0 := P.eq_zero_of_infinite_isRoot (hS.mono fun x hx => by simpa [hQ] using hc x hx)
  have hzero : z = 0 := Prod.ext ((injective_ofFn (m+1)) (by simpa [P] using hP))
    ((injective_ofFn (n+1)) (by simpa [Q] using hQ))
  simp [hzero] at hz

private lemma remove_poles {S : Set 𝕜} (hs : Preperfect S) {f : 𝕜 → 𝕜} (hf : ContinuousOn f S)
    (P Q : 𝕜[X]) (hq : Q ≠ 0) (he : ∀ x ∈ S, P.eval x = f x * Q.eval x) :
    ∃ A B : 𝕜[X], A.natDegree ≤ P.natDegree ∧ B.natDegree ≤ Q.natDegree ∧
      (∀ x ∈ S, B.eval x ≠ 0) ∧ ∀ x ∈ S, f x = A.eval x / B.eval x := by
  classical
  by_cases hb : ∀ x ∈ S, Q.eval x ≠ 0
  · exact ⟨P, Q, le_rfl, le_rfl, hb, fun x hx => (eq_div_iff (hb x hx)).mpr (he x hx).symm⟩
  push Not at hb; obtain ⟨z, hz, hQ⟩ := hb
  obtain ⟨A, hA⟩ := dvd_iff_isRoot.mpr (show P.IsRoot z by simp [IsRoot, he z hz, hQ])
  obtain ⟨B, hB⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot z from hQ)
  have hB₀ : B ≠ 0 := by intro h; simp [hB, h] at hq
  have hdB : Q.natDegree = 1 + B.natDegree := by
    rw [hB, natDegree_mul (X_sub_C_ne_zero z) hB₀, natDegree_X_sub_C]
  have hdA : A.natDegree ≤ P.natDegree := by
    by_cases h : A = 0
    · simp [h]
    · rw [hA, natDegree_mul (X_sub_C_ne_zero z) h, natDegree_X_sub_C]; omega
  have he' : EqOn (fun x => A.eval x) (fun x => f x * B.eval x) (S \ {z}) := by
    intro x hx
    have h := he x hx.1; rw [hA, hB, eval_mul, eval_mul, eval_sub, eval_X, eval_C] at h
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show x ≠ z from hx.2)); linear_combination h
  have hfull := he'.of_subset_closure A.continuous.continuousOn (hf.mul B.continuous.continuousOn)
    sdiff_subset (show S ⊆ closure (S \ {z}) by
      intro x hx; by_cases h : x = z
      · subst x; exact mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp (hs z hz))
      · exact subset_closure ⟨hx, h⟩)
  obtain ⟨A', B', h₁, h₂, h₃, h₄⟩ := remove_poles hs hf A B hB₀ (fun x hx => hfull hx)
  exact ⟨A', B', h₁.trans hdA, h₂.trans (by omega), h₃, h₄⟩
termination_by Q.natDegree
decreasing_by omega

/-- **Continuous pointwise limits of rational functions of fixed degree bounds.** Let $S$ be an
infinite subset of the real or complex numbers with no isolated points. Suppose the rational
functions $P_k/Q_k$ converge pointwise on $S$ to a continuous function $f$, where every
$P_k,Q_k$ has degree at most $m,n$, respectively, and every $Q_k$ is nowhere zero on $S$.
Then $f$ itself agrees on $S$ with $P/Q$ with the same degree bounds and $Q$ nowhere zero on $S$.

Source: proved here. -/
theorem exists_quotient_of_tendsto_of_continuousOn {S : Set 𝕜} (hS : S.Infinite)
    (hs : Preperfect S) {f : 𝕜 → 𝕜} (hf : ContinuousOn f S) {m n : ℕ} {p q : ℕ → 𝕜[X]}
    (hp : ∀ k, (p k).natDegree ≤ m) (hq : ∀ k, (q k).natDegree ≤ n)
    (hden : ∀ k, ∀ x ∈ S, (q k).eval x ≠ 0)
    (hlim : ∀ x ∈ S, Tendsto (fun k => (p k).eval x / (q k).eval x) atTop (𝓝 (f x))) :
    ∃ P Q : 𝕜[X], P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ (∀ x ∈ S, Q.eval x ≠ 0) ∧
      ∀ x ∈ S, f x = P.eval x / Q.eval x := by
  obtain ⟨P, Q, hm, hn, hQ, he⟩ := exists_cross_of_tendsto_bounded_quotients hS hp hq hden hlim
  obtain ⟨A, B, hA, hB, h₁, h₂⟩ := remove_poles hs hf P Q hQ he
  exact ⟨A, B, hA.trans hm, hB.trans hn, h₁, h₂⟩

end Polynomial
