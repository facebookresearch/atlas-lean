/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Iterate
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Sparsify
public import MathlibExt.Combinatorics.LinearHypergraph.Counting
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Constants for the nibble

The choice of constants behind Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618:
with $\varepsilon = \kappa / (100 r^2)$ and $T \ge 10/(\kappa\varepsilon)$ rounds, the coverage
guaranteed by `nibble_iterate` is at least a $1 - \kappa/5$ fraction of $\Phi(S)/D_0$
(`coverage_sum_ge`). Also: $\Phi_H(S) = \sum_{v \in S} d_H(v)$ (`setWeight_eq_sum_degree`) and a
linear hypergraph with edges of size at least `2` has at most $n^2$ edges
(`card_le_sq_of_isLinear`).
-/

@[expose] public section

open Finset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

-- **Double counting.** $\Phi_H(S) = \sum_{e \in H} |S \cap e| = \sum_{v \in S} d_H(v)$.
theorem setWeight_eq_sum_degree {V : Type} [DecidableEq V] (H : Finset (Finset V))
    (S : Finset V) : setWeight H S = ∑ v ∈ S, (degree H v : ℝ) := by
  unfold setWeight degree
  have h1 : ∀ e : Finset V, ((S ∩ e).card : ℝ) = ∑ v ∈ S, (if v ∈ e then (1 : ℝ) else 0) := by
    intro e
    rw [sum_boole, ← filter_mem_eq_inter]
  have h2 : ∀ v : V, ((H.filter fun e => v ∈ e).card : ℝ) =
      ∑ e ∈ H, (if v ∈ e then (1 : ℝ) else 0) := by
    intro v
    rw [sum_boole]
  simp_rw [h1, h2]
  exact sum_comm

/-- **Few edges in a linear hypergraph.** Let $H$ be a linear hypergraph (two distinct edges share
at most one vertex) on a finite vertex set $V$ with $n = |V|$, every edge of which has at least $2$
vertices. Then $H$ has at most $n^2$ edges. -/
theorem card_le_sq_of_isLinear {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card) : H.card ≤ Fintype.card V ^ 2 := by
  have h := hH.sum_choose_two_le
  have h1 : H.card ≤ ∑ e ∈ H, e.card.choose 2 := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun e he => by
      have := Nat.choose_le_choose 2 (h2 e he)
      simpa using this
  calc H.card ≤ (Fintype.card V).choose 2 := h1.trans h
    _ ≤ Fintype.card V ^ 2 := (Nat.choose_le_pow _ _).trans (by simp)

-- **The coverage constant.** For `r ≥ 2`, $0 < \kappa < 1$, $\varepsilon = \kappa/(100 r^2)$ and
-- $T \ge 10/(\kappa \varepsilon)$, $\varepsilon (1 - (r+2)\varepsilon) \sum_{j < T}
-- (\gamma/\beta)^j \ge 1 - \kappa/5$, where $\beta$ = `capFactor r ε` and $\gamma$ =
-- `weightFactor r ε`.
theorem coverage_sum_ge {r : ℕ} (hr2 : 2 ≤ r) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {T : ℕ}
    (hT : 10 / (κ * (κ / (100 * r ^ 2))) ≤ T) :
    1 - κ / 5 ≤ κ / (100 * r ^ 2) * (1 - (r + 2) * (κ / (100 * r ^ 2))) *
      ∑ j ∈ range T,
        (weightFactor r (κ / (100 * r ^ 2)) / capFactor r (κ / (100 * r ^ 2))) ^ j := by
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  set ε := κ / (100 * r ^ 2) with hεdef
  have hr20 : (0 : ℝ) < 100 * r ^ 2 := by positivity
  have hε : 0 < ε := by positivity
  have hεr : ε * (100 * r ^ 2) = κ := by rw [hεdef]; field_simp
  have h8 : 8 * r * ε ≤ 1 := by nlinarith
  have hb : 8 * r ^ 2 * ε = 8 / 100 * κ := by nlinarith
  have ha : ((r : ℝ) + 2) * ε ≤ κ / 100 := by
    have h1 : (r : ℝ) + 2 ≤ r ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hε.le]
  set β := capFactor r ε with hβ
  set γ := weightFactor r ε with hγ
  set ρ := 1 - ε - 8 * r ^ 2 * ε ^ 2 with hρ
  have hβ0 : 0 < β := by rw [hβ, capFactor]; nlinarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; nlinarith
  have hρ1 : ρ < 1 := by rw [hρ]; nlinarith
  have hρx : ρ ≤ γ / β := by
    rw [le_div_iff₀ hβ0, hβ, hγ, capFactor, weightFactor, hρ]
    have h3 : 8 * (r : ℝ) ^ 3 * ε ≤ r ^ 2 := by nlinarith
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith [mul_le_mul_of_nonneg_right h3 hε2, sq_nonneg (r * ε)]
  have hsum : ∑ j ∈ range T, ρ ^ j ≤ ∑ j ∈ range T, (γ / β) ^ j :=
    sum_le_sum fun j _ => pow_le_pow_left₀ hρ0 hρx j
  have hgeom : ∑ j ∈ range T, ρ ^ j = (1 - ρ ^ T) / (ε * (1 + 8 * r ^ 2 * ε)) := by
    rw [geom_sum_eq hρ1.ne, show ρ ^ T - 1 = -(1 - ρ ^ T) by ring,
      show ρ - 1 = -(ε * (1 + 8 * r ^ 2 * ε)) by rw [hρ]; ring, neg_div_neg_eq]
  -- `ρ ^ T ≤ κ / 10`
  have hpowε : (1 - ε) ^ T ≤ 1 / (1 + T * ε) := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε) T
    have h2 : (1 - ε) ^ T * (1 + ε) ^ T ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    rw [le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ (1 - ε) ^ T := pow_nonneg (by nlinarith) T
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  have hTε : 10 / κ ≤ T * ε := by
    rw [div_le_iff₀ (by positivity)] at hT
    rw [div_le_iff₀ hκ0]
    nlinarith
  have hρT : ρ ^ T ≤ κ / 10 := by
    have h1 : ρ ^ T ≤ (1 - ε) ^ T := pow_le_pow_left₀ hρ0 (by rw [hρ]; nlinarith) T
    have h2 : 1 / (1 + T * ε) ≤ κ / 10 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hκ0] at hTε
      nlinarith
    linarith
  have hρT0 : 0 ≤ ρ ^ T := pow_nonneg hρ0 T
  have hcov0 : 0 ≤ 1 - ((r : ℝ) + 2) * ε := by linarith
  calc 1 - κ / 5 ≤ (1 - ((r : ℝ) + 2) * ε) * (1 - ρ ^ T) / (1 + 8 * r ^ 2 * ε) := by
        rw [le_div_iff₀ (by positivity), hb]
        nlinarith [mul_le_mul_of_nonneg_left hρT hcov0]
    _ = ε * (1 - ((r : ℝ) + 2) * ε) * ((1 - ρ ^ T) / (ε * (1 + 8 * r ^ 2 * ε))) := by
        field_simp
    _ ≤ ε * (1 - ((r : ℝ) + 2) * ε) * ∑ j ∈ range T, (γ / β) ^ j := by
        rw [← hgeom]
        exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hε.le hcov0)

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
