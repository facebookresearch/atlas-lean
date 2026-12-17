/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LocallySparseColoring.Assembly
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Colouring locally sparse graphs

A graph of maximum degree at most `Δ` is `ζ`-sparse when the neighbourhood of every vertex spans
at most `(1 - ζ) C(Δ, 2)` edges. M. Molloy and B. Reed (*Graph Colouring and the Probabilistic
Method*, Springer, 2002, Theorem 10.5 (not read; unverified)) proved that such graphs have chromatic
number at most `(1 - ζ / e⁶) Δ` once `Δ` is large in terms of `ζ`. D. Y. Kang, T. Kelly, D. Kühn, A.
Methuku and D. Osthus use it as Theorem 6.4 of *A proof of the Erdős–Faber–Lovász conjecture* (Ann.
of Math. 198 (2023), 537–618), where any bound `(1 - c ζ^j) Δ` with explicit `c > 0` and `j ≥ 1`
serves after adjusting their constants.

This file proves the bound `(1 - ζ³ / 10⁹) Δ` (`chromaticNumber_le_of_locallySparse`) by one
round of the naive colouring procedure: each vertex is activated with probability `1 / m`,
`m = ⌈2000 / ζ⌉`, and takes a uniformly random colour from `k = ⌊(1 - ζ³ / 10⁹) Δ⌋` colours;
conflicting vertices are uncoloured; the local lemma shows that, with positive probability,
every vertex of degree at least `k` sees enough repeated kept colours; the colouring is then
completed greedily.

## Main results

* `card_nonAdjPairs_add_two_mul_card_edgeFinset`: the ordered non-adjacent pairs of neighbours
  of `v` and twice the edges spanned by its neighbourhood make up all `d (d - 1)` ordered pairs.
* `chromaticNumber_le_of_locallySparse`: the colouring theorem for locally sparse graphs.
-/

@[expose] public section

open Finset Filter

namespace MathlibExt.Combinatorics.SimpleGraph.LocallySparse

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

-- The ordered non-adjacent pairs of distinct neighbours of `v` and twice the number of edges
-- of the graph induced on the neighbourhood of `v` add up to `d (d - 1)`, `d = deg v`.
theorem card_nonAdjPairs_add_two_mul_card_edgeFinset (v : V) :
    (nonAdjPairs G v).card + 2 * (G.induce (G.neighborSet v)).edgeFinset.card =
      G.degree v * (G.degree v - 1) := by
  classical
  set s := G.neighborFinset v with hs
  set P := (s ×ˢ s).filter fun p : V × V => G.Adj p.1 p.2 with hP
  have hdart : Fintype.card (G.induce (G.neighborSet v)).Dart = P.card := by
    rw [← Fintype.card_coe P]
    refine Fintype.card_congr
      { toFun := fun d => ⟨(d.fst.1, d.snd.1), by
          simp only [hP, hs, mem_filter, mem_product, SimpleGraph.mem_neighborFinset]
          exact ⟨⟨d.fst.2, d.snd.2⟩, d.adj⟩⟩
        invFun := fun p => ⟨(⟨p.1.1, (G.mem_neighborFinset v _).1
            (mem_product.mp (mem_filter.mp p.2).1).1⟩, ⟨p.1.2, (G.mem_neighborFinset v _).1
            (mem_product.mp (mem_filter.mp p.2).1).2⟩), (mem_filter.mp p.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h2 := (G.induce (G.neighborSet v)).dart_card_eq_twice_card_edges
  have hNE : nonAdjPairs G v = s.offDiag.filter fun p => ¬G.Adj p.1 p.2 := by
    ext p
    simp [nonAdjPairs, hs, mem_offDiag, and_assoc]
  have hP' : P = s.offDiag.filter fun p => G.Adj p.1 p.2 := by
    ext p
    simp only [hP, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2, G.ne_of_adj h3⟩, h3⟩
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  have hsplit := card_filter_add_card_filter_not (s := s.offDiag)
    (fun p : V × V => G.Adj p.1 p.2)
  rw [← hP', ← hNE, offDiag_card, hs, G.card_neighborFinset_eq_degree] at hsplit
  rw [Nat.mul_sub_one]
  omega

/-- `μ^τ / τ! ≤ 2^{-τ}` when `2 e μ ≤ τ`. -/
private theorem pow_div_factorial_le_half_pow {μ : ℝ} (hμ : 0 ≤ μ) {τ : ℕ}
    (h : 2 * Real.exp 1 * μ ≤ τ) : μ ^ τ / τ.factorial ≤ (1 / 2) ^ τ := by
  have hfac : (0 : ℝ) < τ.factorial := by exact_mod_cast τ.factorial_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : (2 * Real.exp 1 * μ) ^ τ ≤ (τ : ℝ) ^ τ :=
    pow_le_pow_left₀ (by positivity) h τ
  have h2 : (τ : ℝ) ^ τ / τ.factorial ≤ Real.exp τ :=
    Real.pow_div_factorial_le_exp _ (by positivity) τ
  have h3 : Real.exp τ = Real.exp 1 ^ τ := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_le_iff₀ hfac, h3] at h2
  rw [mul_pow, mul_pow] at h1
  have hpos : 0 < Real.exp 1 ^ τ := pow_pos he τ
  have h2pos : (0 : ℝ) < 2 ^ τ := pow_pos two_pos τ
  have key : 2 ^ τ * μ ^ τ ≤ τ.factorial := by
    have h4 : Real.exp 1 ^ τ * (2 ^ τ * μ ^ τ) ≤ Real.exp 1 ^ τ * τ.factorial := by
      have := h1.trans h2
      linarith
    exact le_of_mul_le_mul_left h4 hpos
  rw [div_le_iff₀ hfac, div_pow, one_pow, one_div, inv_mul_eq_div, le_div_iff₀ h2pos]
  linarith

/-- `2^{-τ} ≤ e^{-s / 2}` when `s ≤ τ`. -/
private theorem half_pow_le_exp {τ : ℕ} {s : ℝ} (h : s ≤ τ) :
    (1 / 2 : ℝ) ^ τ ≤ Real.exp (-s / 2) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have h4 : Real.exp (1 / 2) ≤ 2 := by nlinarith
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    rw [le_inv_comm₀ (by norm_num) h3]
    linarith
  calc (1 / 2 : ℝ) ^ τ ≤ Real.exp (-1 / 2) ^ τ := pow_le_pow_left₀ (by norm_num) hhalf τ
    _ = Real.exp (-(τ : ℝ) / 2) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-s / 2) := Real.exp_le_exp.mpr (by linarith)

/-- `30 X⁴ e^{-γ X} ≤ 1` when `X ≥ 3600 / γ⁵`. -/
private theorem mul_pow_four_mul_exp_neg_le {γ X : ℝ} (hγ : 0 < γ) (hX0 : 0 < X)
    (hX : 3600 / γ ^ 5 ≤ X) : 30 * X ^ 4 * Real.exp (-(γ * X)) ≤ 1 := by
  have h5 : (γ * X) ^ 5 / 120 ≤ Real.exp (γ * X) := by
    have := Real.pow_div_factorial_le_exp (γ * X) (by positivity) 5
    simpa [Nat.factorial] using this
  have hγ5 : 0 < γ ^ 5 := pow_pos hγ 5
  have hX' : 3600 ≤ γ ^ 5 * X := by
    rw [div_le_iff₀ hγ5] at hX
    linarith
  have h30 : 30 * X ^ 4 ≤ (γ * X) ^ 5 / 120 := by
    rw [mul_pow]
    have : 0 ≤ X ^ 4 := by positivity
    nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith

/-- Ordered non-adjacent pairs: `ζ X² / 4 ≤ d (d - 1) - (1 - ζ) X (X - 1)` once
`d > (1 - ε) X - 1` with `ε ≤ ζ / 4` small and `ζ X ≥ 12`. -/
private theorem nonAdj_bound {X ε ζ k d : ℝ} (hX3 : 3 ≤ X) (hζX : 12 ≤ ζ * X) (hε0 : 0 ≤ ε)
    (hεζ : ε ≤ ζ / 4) (hε1 : ε ≤ 1 / 1000) (hk2 : (1 - ε) * X - 1 < k) (hkd : k ≤ d) :
    ζ * X ^ 2 / 4 ≤ d * (d - 1) - (1 - ζ) * (X * (X - 1)) := by
  have hX0 : 0 ≤ X := by linarith
  have hεX : ε * X ≤ 1 / 1000 * X := mul_le_mul_of_nonneg_right hε1 hX0
  set y := (1 - ε) * X - 1 with hy
  have hy1 : 1 ≤ y := by rw [hy]; linarith
  have hyd : y ≤ d := by linarith
  have h1 : y * (y - 1) ≤ d * (d - 1) := by
    have := mul_nonneg (sub_nonneg.2 hyd) (by linarith : (0 : ℝ) ≤ d + y - 1)
    nlinarith
  have h2 : (1 - 2 * ε) * X ^ 2 - 3 * X ≤ y * (y - 1) := by
    rw [hy]
    have := mul_nonneg (sq_nonneg ε) (sq_nonneg X)
    have := mul_nonneg hε0 hX0
    nlinarith
  have h3 : ε * X ^ 2 ≤ ζ / 4 * X ^ 2 := mul_le_mul_of_nonneg_right hεζ (sq_nonneg X)
  have h4 : 12 * X ≤ ζ * X * X := mul_le_mul_of_nonneg_right hζX hX0
  have h5 : 0 ≤ ζ * X := by linarith
  nlinarith

/-- The saving inequality of `colorable_of_params` for the chosen parameters. -/
private theorem save_bound {X ε ζ m k τ : ℝ} (hX0 : 0 < X) (hζ : 0 < ζ) (hm : 2000 ≤ m)
    (hkX : k ≤ X) (hkhalf : X / 2 ≤ k) (hk2 : (1 - ε) * X - 1 < k)
    (hεm : ε * (64 * m ^ 2) ≤ ζ) (hX64 : 64 * m ^ 2 / ζ + 1 ≤ X)
    (hτ2 : τ < ζ * X / (64 * m ^ 2) + 1) :
    X + ζ * X / (64 * m ^ 2) + τ < k + ζ * X ^ 2 / 4 * k *
      ((1 / (m * k)) ^ 2 - X * (1 / (m * k)) ^ 3) / 2 + 1 := by
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  have hmk : 0 < m * k := by positivity
  have hXq : X * (1 / (m * k)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hmk]
    have := mul_le_mul hm hkhalf (by linarith) hm0.le
    linarith
  have hfac : (1 / (m * k)) ^ 2 - X * (1 / (m * k)) ^ 3 =
      (1 / (m * k)) ^ 2 * (1 - X * (1 / (m * k))) := by ring
  have hLkq : ζ * X ^ 2 / 4 * k * (1 / (m * k)) ^ 2 = ζ * X ^ 2 / (4 * m ^ 2 * k) := by
    field_simp
  have hLkq2 : ζ * X / (4 * m ^ 2) ≤ ζ * X ^ 2 / (4 * m ^ 2 * k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ ζ * X * (4 * m ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hkX h0
    nlinarith
  have hmain : 4 * (ζ * X / (64 * m ^ 2)) ≤
      ζ * X ^ 2 / 4 * k * ((1 / (m * k)) ^ 2 - X * (1 / (m * k)) ^ 3) / 2 := by
    rw [hfac, ← mul_assoc, hLkq]
    have h0 : 0 ≤ ζ * X ^ 2 / (4 * m ^ 2 * k) := by positivity
    have : ζ * X ^ 2 / (4 * m ^ 2 * k) * (1 / 2) ≤
        ζ * X ^ 2 / (4 * m ^ 2 * k) * (1 - X * (1 / (m * k))) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h16 : 4 * (ζ * X / (64 * m ^ 2)) = ζ * X / (4 * m ^ 2) / 4 := by
      field_simp; ring
    rw [h16]
    linarith
  have hεX : ε * X ≤ ζ * X / (64 * m ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hεm hX0.le
    linarith
  have ht1 : 1 < ζ * X / (64 * m ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have : 64 * m ^ 2 / ζ < X := by linarith
    rw [div_lt_iff₀ hζ] at this
    linarith
  nlinarith

/-- The local lemma condition of `colorable_of_params` for the chosen parameters. -/
private theorem lll_bound {X ζ m k : ℝ} {τ : ℕ} (hX3 : 3 ≤ X) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hm : 1 ≤ m) (hmζ : 2000 ≤ m * ζ) (hkhalf : X / 2 ≤ k)
    (hτ1 : ζ * X / (64 * m ^ 2) ≤ τ) (hX36 : 3600 / (ζ ^ 2 / (16384 * m ^ 4)) ^ 5 ≤ X) :
    Real.exp 1 * (Real.exp (-(ζ * X / (64 * m ^ 2)) ^ 2 / (2 * (X + 1))) +
      (k * X ^ 3 * (1 / (m * k)) ^ 3) ^ τ / τ.factorial) * (X ^ 2 * (X + 1) ^ 2 + 1) ≤ 1 := by
  have hX0 : 0 < X := by linarith
  have hm0 : 0 < m := by linarith
  have hk0 : 0 < k := by linarith
  set γ : ℝ := ζ ^ 2 / (16384 * m ^ 4) with hγ
  have hγpos : 0 < γ := by positivity
  set t : ℝ := ζ * X / (64 * m ^ 2) with ht
  have hT1 : Real.exp (-t ^ 2 / (2 * (X + 1))) ≤ Real.exp (-(γ * X)) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
    have hγX : γ * X = t ^ 2 / (4 * X) := by
      rw [hγ, ht]; field_simp; ring
    rw [hγX, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left (by linarith : 2 * (X + 1) ≤ 4 * X) (sq_nonneg t)
    linarith
  set μ : ℝ := k * X ^ 3 * (1 / (m * k)) ^ 3 with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 4 * X / m ^ 3 := by
    have : μ = X ^ 3 / (m ^ 3 * k ^ 2) := by rw [hμ]; field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk2' : X ^ 2 / 4 ≤ k ^ 2 := by nlinarith
    have h0 : 0 ≤ 4 * X * m ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left hk2' h0
    nlinarith
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2eμ : 2 * Real.exp 1 * μ ≤ τ := by
    have h1 : 2 * Real.exp 1 * μ ≤ 2 * 3 * (4 * X / m ^ 3) := by
      have := Real.exp_pos 1
      have := mul_le_mul he3.le hμ1 hμ0 (by norm_num)
      linarith
    have h2 : 2 * 3 * (4 * X / m ^ 3) ≤ t := by
      rw [ht, show 2 * 3 * (4 * X / m ^ 3) = 24 * X / m ^ 3 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 0 ≤ X * m ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hmζ h0
      linarith
    linarith
  have hT2 : μ ^ τ / τ.factorial ≤ Real.exp (-(γ * X)) := by
    refine (pow_div_factorial_le_half_pow hμ0 h2eμ).trans
      ((half_pow_le_exp hτ1).trans (Real.exp_le_exp.mpr ?_))
    have : γ * X ≤ t / 2 := by
      have ht2 : t / 2 = ζ * X / (128 * m ^ 2) := by rw [ht]; ring
      rw [ht2, hγ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hζm : ζ ≤ 128 * m ^ 2 := by nlinarith
      have h0 : 0 ≤ ζ * X * (128 * m ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_left hζm h0
      linarith
    linarith
  have hpoly : X ^ 2 * (X + 1) ^ 2 + 1 ≤ 5 * X ^ 4 := by
    have h1 : (X + 1) ^ 2 ≤ 2 * X ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg X)
    have h3 : 1 ≤ X ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have hfin := mul_pow_four_mul_exp_neg_le hγpos hX0 hX36
  calc Real.exp 1 * (Real.exp (-t ^ 2 / (2 * (X + 1))) + μ ^ τ / τ.factorial) *
        (X ^ 2 * (X + 1) ^ 2 + 1)
      ≤ 3 * (2 * Real.exp (-(γ * X))) * (5 * X ^ 4) := by
        have hb : 0 ≤ Real.exp (-t ^ 2 / (2 * (X + 1))) + μ ^ τ / τ.factorial := by
          positivity
        have h1 : Real.exp 1 * (Real.exp (-t ^ 2 / (2 * (X + 1))) + μ ^ τ / τ.factorial) ≤
            3 * (2 * Real.exp (-(γ * X))) :=
          mul_le_mul he3.le (by linarith) hb (by norm_num)
        exact mul_le_mul h1 hpoly (by positivity) (by positivity)
    _ = 30 * X ^ 4 * Real.exp (-(γ * X)) := by ring
    _ ≤ 1 := hfin

/-- **Colouring locally sparse graphs.** For every real $\zeta$ with $0 < \zeta \le 1$ there is
$\Delta_0$ such that the following holds for every natural number $\Delta \ge \Delta_0$. Let $G$
be a simple graph on a finite vertex set with maximum degree at most $\Delta$, and suppose that
for every vertex $v$ the subgraph of $G$ induced on the neighbourhood of $v$ has at most
$(1 - \zeta) \binom{\Delta}{2}$ edges. Then
$$\chi(G) \le \left\lfloor \left(1 - \frac{\zeta^3}{10^9}\right) \Delta \right\rfloor.$$

This is Theorem 10.5 of Molloy and Reed (not read; unverified) with the weaker constant
$\zeta^3 / 10^9$ in place of $\zeta / e^6$; Kang, Kelly, Kühn, Methuku and Osthus use it as their
Theorem 6.4.

Sources:
- [M. Molloy and B. Reed, *Graph Colouring and the Probabilistic Method* (Theorem
  10.5)][molloy2002graph] (not read; unverified).
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 6.4)][kang2023efl]. -/
theorem chromaticNumber_le_of_locallySparse :
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∀ᶠ Δ in atTop, ∀ (W : Type*) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], G.maxDegree ≤ Δ →
      (∀ v, ((G.induce (G.neighborSet v)).edgeFinset.card : ℝ) ≤ (1 - ζ) * (Δ.choose 2)) →
      (G.chromaticNumber : ℕ∞) ≤ ⌊(1 - 1 / 10 ^ 9 * ζ ^ 3) * Δ⌋₊ := by
  intro ζ hζ hζ1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈2000 / ζ⌉₊ := ⟨_, rfl⟩
  have hm1 : 2000 / ζ ≤ (m : ℝ) := hm ▸ Nat.le_ceil _
  have hm2 : (m : ℝ) < 2000 / ζ + 1 := hm ▸ Nat.ceil_lt_add_one (by positivity)
  have h2000 : (2000 : ℝ) ≤ 2000 / ζ := by
    rw [le_div_iff₀ hζ]; linarith
  have hmge : (2000 : ℝ) ≤ m := h2000.trans hm1
  have hmζ1 : 2000 ≤ (m : ℝ) * ζ := by
    have := mul_le_mul_of_nonneg_right hm1 hζ.le
    rwa [div_mul_cancel₀ _ hζ.ne'] at this
  have hmζ2 : (m : ℝ) * ζ ≤ 2001 := by
    have h := mul_le_mul_of_nonneg_right hm2.le hζ.le
    rw [add_mul, div_mul_cancel₀ _ hζ.ne', one_mul] at h
    linarith
  have hmpos : (0 : ℝ) < m := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (max 3 (12 / ζ))
      (max (64 * (m : ℝ) ^ 2 / ζ + 1) (3600 / (ζ ^ 2 / (16384 * (m : ℝ) ^ 4)) ^ 5)) :=
    ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop ⌈M⌉₊] with Δ hΔM
  intro W _ _ G _ hΔ hsp
  have hXM : M ≤ Δ := Nat.ceil_le.mp hΔM
  rw [hM] at hXM
  obtain ⟨⟨hX3, hX12⟩, hX64, hX36⟩ :
      (3 ≤ (Δ : ℝ) ∧ 12 / ζ ≤ (Δ : ℝ)) ∧ 64 * (m : ℝ) ^ 2 / ζ + 1 ≤ (Δ : ℝ) ∧
        3600 / (ζ ^ 2 / (16384 * (m : ℝ) ^ 4)) ^ 5 ≤ (Δ : ℝ) := by
    simpa only [max_le_iff] using hXM
  have hX0 : (0 : ℝ) < Δ := by linarith
  have hζX : 12 ≤ ζ * Δ := by
    rw [div_le_iff₀ hζ] at hX12
    linarith
  -- the error term `ε = ζ³ / 10⁹`
  have hε0 : 0 ≤ 1 / 10 ^ 9 * ζ ^ 3 := by positivity
  have hζ3 : ζ ^ 3 ≤ ζ := by
    calc ζ ^ 3 = ζ * ζ ^ 2 := by ring
      _ ≤ ζ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hζ.le hζ1) hζ.le
      _ = ζ := mul_one ζ
  have hεsmall : 1 / 10 ^ 9 * ζ ^ 3 ≤ 1 / 1000 := by linarith
  have hεζ : 1 / 10 ^ 9 * ζ ^ 3 ≤ ζ / 4 := by linarith
  have hεm : 1 / 10 ^ 9 * ζ ^ 3 * (64 * (m : ℝ) ^ 2) ≤ ζ := by
    have h1 : ((m : ℝ) * ζ) ^ 2 ≤ 2001 ^ 2 := pow_le_pow_left₀ (by positivity) hmζ2 2
    have h3 : 1 / 10 ^ 9 * ζ ^ 3 * (64 * (m : ℝ) ^ 2) =
        ζ * (64 * ((m : ℝ) * ζ) ^ 2 / 10 ^ 9) := by ring
    rw [h3]
    have h4 : 64 * ((m : ℝ) * ζ) ^ 2 / 10 ^ 9 ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith
    calc ζ * (64 * ((m : ℝ) * ζ) ^ 2 / 10 ^ 9) ≤ ζ * 1 := mul_le_mul_of_nonneg_left h4 hζ.le
      _ = ζ := mul_one ζ
  -- the number of colours `k`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(1 - 1 / 10 ^ 9 * ζ ^ 3) * (Δ : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hk]
  have hpos1 : 0 ≤ (1 - 1 / 10 ^ 9 * ζ ^ 3) * (Δ : ℝ) := by
    apply mul_nonneg <;> linarith
  have hk1 : (k : ℝ) ≤ (1 - 1 / 10 ^ 9 * ζ ^ 3) * Δ := hk ▸ Nat.floor_le hpos1
  have hk2 : (1 - 1 / 10 ^ 9 * ζ ^ 3) * (Δ : ℝ) - 1 < k := by
    have := Nat.lt_floor_add_one ((1 - 1 / 10 ^ 9 * ζ ^ 3) * (Δ : ℝ))
    rw [← hk] at this
    linarith
  have hεX : 1 / 10 ^ 9 * ζ ^ 3 * (Δ : ℝ) ≤ 1 / 1000 * Δ :=
    mul_le_mul_of_nonneg_right hεsmall hX0.le
  have hkX : (k : ℝ) ≤ Δ := by
    have : 0 ≤ 1 / 10 ^ 9 * ζ ^ 3 * (Δ : ℝ) := by positivity
    linarith
  have hkhalf : (Δ : ℝ) / 2 ≤ k := by linarith
  have hkR : (0 : ℝ) < k := by linarith
  have hkpos : 0 < k := by exact_mod_cast hkR
  have hmk : ((m * k : ℕ) : ℝ) = (m : ℝ) * k := by push_cast; ring
  have hNΔ : (Δ : ℝ) ≤ ((m * k : ℕ) : ℝ) := by
    rw [hmk]
    have := mul_le_mul hmge hkhalf (by linarith) hmpos.le
    linarith
  have hq : ((m * k : ℕ) : ℝ)⁻¹ = 1 / ((m : ℝ) * k) := by rw [hmk, one_div]
  have htpos : 0 < ζ * (Δ : ℝ) / (64 * (m : ℝ) ^ 2) := by positivity
  refine SimpleGraph.Colorable.chromaticNumber_le
    (colorable_of_params (Δ := Δ) (k := k) (m := m) (τ := ⌈ζ * (Δ : ℝ) / (64 * (m : ℝ) ^ 2)⌉₊)
      (L := ζ * (Δ : ℝ) ^ 2 / 4) (t := ζ * (Δ : ℝ) / (64 * (m : ℝ) ^ 2)) hkpos
      (by exact_mod_cast hmpos) hΔ hNΔ ?_ htpos ?_ ?_)
  · -- every vertex of degree at least `k` has many non-adjacent pairs of neighbours
    intro v hkv
    have hbr := card_nonAdjPairs_add_two_mul_card_edgeFinset (G := G) v
    have hd1 : 1 ≤ G.degree v := hkpos.trans_le hkv
    have hbrR : ((nonAdjPairs G v).card : ℝ) +
        2 * ((G.induce (G.neighborSet v)).edgeFinset.card : ℝ) =
        (G.degree v : ℝ) * ((G.degree v : ℝ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hbr
      push_cast [Nat.cast_sub hd1] at this
      linarith
    have he := hsp v
    rw [Nat.cast_choose_two] at he
    have hdk : (k : ℝ) ≤ G.degree v := by exact_mod_cast hkv
    have := nonAdj_bound hX3 hζX hε0 hεζ hεsmall hk2 hdk
    linarith
  · rw [hq]
    exact save_bound hX0 hζ hmge hkX hkhalf hk2 hεm hX64
      (Nat.ceil_lt_add_one htpos.le)
  · rw [hq]
    exact lll_bound hX3 hζ hζ1 (by linarith) hmζ1 hkhalf (Nat.le_ceil _) hX36

end MathlibExt.Combinatorics.SimpleGraph.LocallySparse
