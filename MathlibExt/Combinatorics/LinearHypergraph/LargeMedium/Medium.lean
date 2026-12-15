/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.Bounded
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools
import MathlibExt.Combinatorics.LinearHypergraph.Counting

/-!
# Colouring medium edges (Proposition 6.10)

Proposition 6.10 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698): for
$0 < 1/n_0 \ll 1/r_0 \ll 1/r_1 \ll \gamma < 1$, every linear hypergraph on $n \ge n_0$ vertices
with all edge sizes in $[r_1, r_0]$ has a $\gamma$-bounded proper edge colouring with at most
$\gamma n$ colours.

## Proof

Every vertex lies in at most $D = \lfloor n/(r_1 - 1) \rfloor \ge \sqrt n$ edges, so the case
$D \ge \sqrt n$ of Kahn's theorem (Theorem 4.6′, `Thm46wStatement`, with $\alpha = 1/2$ and no
forbidden colours) colours $H$ with $\lceil 3D/2 \rceil$ colours, and Proposition 6.8 (ii) turns
this into a $\gamma$-bounded colouring with at most $2n/(\gamma^2 (r_1 - 1))$ more colours.

## Main results

* `prop_6_10`: `Thm46wStatement → Prop610Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset Filter Topology

/-- **Proposition 6.10 from Theorem 4.6′ (colouring medium edges).** Assume Theorem 4.6′ in
the following form: for every $\alpha \in (0, 1)$, every integer $r \ge 2$ and every
sufficiently large $n$, if $H$ is a linear hypergraph on $n$ vertices whose edges have at most
$r$ vertices, $D \ge \sqrt n$ is an integer with $d_H(v) \le D$ for every vertex $v$, $C$ is a
finite set of at least $(1 + \alpha) D$ colours, and every edge $e$ has a set
$C(e) \subseteq C$ of at most $\alpha D/2$ forbidden colours, then $H$ has a proper edge
colouring $\varphi$ with colours in $C$ and $\varphi(e) \notin C(e)$ for every edge $e$.

Then for every $\gamma \in (0, 1)$, every sufficiently large integer $r_1$, then every
sufficiently large integer $r_0$, and then every sufficiently large $n$ (the hierarchy
$0 < 1/n_0 \ll 1/r_0 \ll 1/r_1 \ll \gamma < 1$), every linear hypergraph $H$ on a finite set of
$n$ vertices all of whose edges $e$ satisfy $r_1 \le |e| \le r_0$ has a $\gamma$-bounded proper
edge colouring with natural-number colours that uses at most $\gamma n$ colours on $H$.

Here $H$ is linear if any two distinct edges share at most one vertex, $d_H(v)$ is the number
of edges containing $v$, an edge colouring is proper if distinct intersecting edges get
distinct colours, and $\gamma$-bounded if every colour is assigned to at most one edge of $H$
or the edges of $H$ of that colour together cover at most $\gamma n$ vertices.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.10. -/
theorem prop_6_10 (h46 : Thm46wStatement) : Prop610Statement := by
  intro γ hγ
  obtain ⟨hγ0, hγ1⟩ := hγ
  filter_upwards [eventually_ge_atTop (⌈8 / γ ^ 3⌉₊ + 2)] with r₁ hr₁
  filter_upwards [eventually_ge_atTop 2] with r₀ hr₀
  filter_upwards [h46 (1 / 2) ⟨by norm_num, by norm_num⟩ r₀ hr₀,
    eventually_ge_atTop (⌈2 / γ⌉₊ + (2 * (r₁ - 1) + 2) ^ 2)] with n h46n hn V _ _ hV H hH hsize
  subst hV
  have hr1 : 1 ≤ r₁ - 1 := by omega
  set R : ℕ := r₁ - 1 with hR
  set N : ℕ := Fintype.card V with hN
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 (by omega)
  have hRR : (8 / γ ^ 3 : ℝ) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈8 / γ ^ 3⌉₊ ≤ R by omega))
  have h8 : 8 ≤ (R : ℝ) * γ ^ 3 := by
    have := hRR
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hγ3 : γ ^ 3 ≤ γ := by
    have := pow_le_pow_of_le_one hγ0.le hγ1.le (by norm_num : 1 ≤ 3)
    rwa [pow_one] at this
  have hγR : 8 ≤ (R : ℝ) * γ := le_trans h8 (mul_le_mul_of_nonneg_left hγ3 hR0.le)
  have hnγ : 2 / γ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ _) hn)
  have hnR : ((2 * R + 2 : ℕ) : ℝ) ^ 2 ≤ N := by
    exact_mod_cast le_trans (Nat.le_add_left _ _) hn
  push_cast at hnR
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hnR
  set D := ⌊(N : ℝ) / R⌋₊ with hD
  have hsqrt : (N : ℝ) ^ (1 / 2 : ℝ) ≤ D := by
    rw [← Real.sqrt_eq_rpow]
    have hs : 2 * (R : ℝ) + 2 ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le hnR
    have hsq : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
    have key : √(N : ℝ) + 1 ≤ N / R := by
      rw [le_div_iff₀ hR0]
      have h1 : √(N : ℝ) * (2 * R + 2) ≤ √(N : ℝ) * √(N : ℝ) :=
        mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      have h2 : (R : ℝ) ≤ √(N : ℝ) * R := by
        have : (1 : ℝ) ≤ √(N : ℝ) := by linarith
        nlinarith
      nlinarith
    have hfl := Nat.lt_floor_add_one ((N : ℝ) / R)
    linarith
  have hdeg : ∀ v, degree H v ≤ D := by
    intro v
    apply Nat.le_floor
    have h := hH.degree_mul_le (v := v) (k := r₁) fun e he _ => (hsize e he).1
    have hN1 : 1 ≤ N := by
      have h4 : (4 : ℝ) ≤ (2 * R + 2) ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hcast : (degree H v : ℝ) * R ≤ N - 1 := by
      have := Nat.cast_le (α := ℝ) |>.2 h
      rwa [Nat.cast_mul, Nat.cast_sub hN1, Nat.cast_one] at this
    rw [le_div_iff₀ hR0]
    linarith
  set k := ⌈(1 + 1 / 2 : ℝ) * D⌉₊ with hk
  have hC : (1 + 1 / 2) * (D : ℝ) ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    exact Nat.le_ceil _
  obtain ⟨φ, hφ, -⟩ := h46n V rfl H D hH (fun e he => (hsize e he).2) hsqrt hdeg (Fin k) hC
    (fun _ => ∅) (fun e _ => by rw [card_empty, Nat.cast_zero]; positivity)
  obtain ⟨c, hc, hb, hcard⟩ := exists_isBoundedColoring_of_edgeColorable hH (r := R) hr1
    (fun e he => by have := (hsize e he).1; omega) hγ0 ⟨φ, hφ⟩
  refine ⟨c, hc, hb, hcard.trans ?_⟩
  have hkR : (k : ℝ) ≤ (1 + 1 / 2) * D + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hDR : (D : ℝ) ≤ N / R := Nat.floor_le (by positivity)
  have h1 : (1 + 1 / 2) * ((N : ℝ) / R) ≤ γ * N / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hR0]
    nlinarith [mul_le_mul_of_nonneg_right hγR hN0.le]
  have h2 : 2 * (N : ℝ) / (γ ^ 2 * R) ≤ γ * N / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h8 hN0.le]
  have h3 : 1 ≤ γ * N / 2 := by
    rw [div_le_iff₀ hγ0] at hnγ
    linarith
  have h4 : (1 + 1 / 2) * (D : ℝ) ≤ (1 + 1 / 2) * ((N : ℝ) / R) :=
    mul_le_mul_of_nonneg_left hDR (by norm_num)
  linarith

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
