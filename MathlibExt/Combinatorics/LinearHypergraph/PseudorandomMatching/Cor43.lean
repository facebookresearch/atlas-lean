/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Cor43Finite
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Corollary 4.3: sparsified pseudorandom matchings

`cor_4_3` proves `Cor43Statement`, Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku
and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023),
537–618: for every `r ≥ 2` and $\kappa, \gamma \in (0, 1)$, for all large `n`, an `r`-uniform
linear `n`-vertex hypergraph whose degrees are all $(1 \pm \kappa) D$ with $D \ge n^{1/100}$ has,
for every family `F` of at most $n^{2 \log n}$ vertex sets, a matching `M` with
$|S \setminus V(M)| = (\gamma \pm 4\kappa)|S|$ for every `S ∈ F` with $|S| \ge D^{1/20}$.

The paper derives it from a theorem of Ehard, Glock and Joos and remarks that a direct Rödl nibble
also works; this development follows the second route (`cor43_finite`): a nibble with equalising
coins analysed by the Kim–Vu inequality, followed by a random deletion of the matching edges.
This file checks that the numerical conditions of `cor43_finite` hold for all large `n`, with
$\lambda = \sqrt c\, D^{1/80}$ for a suitable constant `c`.
-/

@[expose] public section

open Filter Finset Topology

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

private theorem sqrt_rpow_mul {D a : ℝ} (hD : 0 ≤ D) :
    Real.sqrt (D ^ (1 / 20 : ℝ) * a) = D ^ (1 / 40 : ℝ) * Real.sqrt a := by
  rw [Real.sqrt_mul (Real.rpow_nonneg hD _), Real.sqrt_eq_rpow (D ^ (1 / 20 : ℝ)),
    ← Real.rpow_mul hD]
  norm_num

private theorem rpow_eighty_sq {D : ℝ} (hD : 0 ≤ D) :
    (D ^ (1 / 80 : ℝ)) ^ 2 = D ^ (1 / 40 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
  norm_num

/-- For `0 < a ≤ 1` and any `K`, eventually $K + 3 \log x + 2 (\log x)^2 < a x^{1/8000}$. -/
private theorem eventually_log_lt {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K + 3 * Real.log x + 2 * Real.log x ^ 2 < a * x ^ (1 / 8000 : ℝ) := by
  have hb : 0 < a / 16 := by positivity
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16000)).bound hb
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).eventually_ge_atTop
    (2 * (|K| + 1) / a)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with x hx1 hx2 hx3
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx3
  have hpow : (x ^ (1 / 16000 : ℝ)) ^ 2 = x ^ (1 / 8000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx1
  have hp16 : 0 ≤ x ^ (1 / 16000 : ℝ) := Real.rpow_nonneg hx0.le _
  have hle : x ^ (1 / 16000 : ℝ) ≤ x ^ (1 / 8000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx3 (by norm_num)
  have hsq : Real.log x ^ 2 ≤ (a / 16) ^ 2 * x ^ (1 / 8000 : ℝ) := by
    rw [← hpow, ← mul_pow]
    exact pow_le_pow_left₀ hL0 hx1 2
  have hK : K < a * x ^ (1 / 8000 : ℝ) / 2 := by
    rw [div_le_iff₀ ha] at hx2
    have := le_abs_self K
    nlinarith
  have h3 : 3 * Real.log x ≤ 3 * (a / 16) * x ^ (1 / 8000 : ℝ) := by nlinarith
  have h4 : 2 * Real.log x ^ 2 ≤ a / 128 * x ^ (1 / 8000 : ℝ) := by
    have hX : 0 ≤ x ^ (1 / 8000 : ℝ) := Real.rpow_nonneg hx0.le _
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (a / 16) ^ 2 ≤ a / 256) hX]
  have hX : 0 ≤ x ^ (1 / 8000 : ℝ) := Real.rpow_nonneg hx0.le _
  nlinarith

/-- **The union-bound count for large `n`.** If `n ≥ 1`, $|H| \le n^2$,
$|F| \le n^{2 \log n}$, $C > 0$ and $\lambda > \log(10 C) + 3 \log n + 2 (\log n)^2$, then
$(2n + 3|F|)\, C \exp(-\lambda + \log(|H| + n)) < 1$. -/
private theorem count_lt_one {n h f : ℕ} {C lam : ℝ} (hn : 1 ≤ n) (hh : h ≤ n ^ 2)
    (hf : (f : ℝ) ≤ (n : ℝ) ^ (2 * Real.log n)) (hC : 0 < C)
    (hlam : Real.log (10 * C) + 3 * Real.log n + 2 * Real.log n ^ 2 < lam) :
    (2 * n + 3 * f : ℝ) * (C * Real.exp (-lam + Real.log (h + n))) < 1 := by
  set x : ℝ := (n : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hx1
  have hE : (n : ℝ) ^ (2 * Real.log n) = Real.exp (2 * L ^ 2) := by
    rw [Real.rpow_def_of_pos hx0, ← hx, ← hL]
    ring_nf
  rw [hE] at hf
  have hE1 : 1 ≤ Real.exp (2 * L ^ 2) := Real.one_le_exp (by positivity)
  have hh' : (h : ℝ) + x ≤ 2 * x ^ 2 := by
    have : (h : ℝ) ≤ x ^ 2 := by rw [hx]; exact_mod_cast hh
    nlinarith
  have hpos : (0 : ℝ) < h + x := by positivity
  have hexp : Real.exp (-lam + Real.log (h + x)) = (h + x) * Real.exp (-lam) := by
    rw [Real.exp_add, Real.exp_log hpos, mul_comm]
  rw [hexp]
  have hA : (2 * x + 3 * f : ℝ) ≤ 5 * x * Real.exp (2 * L ^ 2) := by nlinarith
  have hx3 : x ^ 3 = Real.exp (3 * L) := by
    rw [show (3 : ℝ) * L = ((3 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hL,
      Real.exp_log hx0]
  have hfin : 10 * C * Real.exp (3 * L + 2 * L ^ 2 - lam) < 1 := by
    have h10 : 0 < 10 * C := by positivity
    have : 3 * L + 2 * L ^ 2 - lam < -Real.log (10 * C) := by linarith
    calc 10 * C * Real.exp (3 * L + 2 * L ^ 2 - lam)
        < 10 * C * Real.exp (-Real.log (10 * C)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 this) h10
      _ = 1 := by rw [Real.exp_neg, Real.exp_log h10]; field_simp
  have hsplit : Real.exp (3 * L + 2 * L ^ 2 - lam) =
      Real.exp (3 * L) * Real.exp (2 * L ^ 2) * Real.exp (-lam) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hel : 0 < Real.exp (-lam) := Real.exp_pos _
  have hA0 : (0 : ℝ) ≤ 2 * x + 3 * f := by positivity
  calc (2 * x + 3 * f : ℝ) * (C * ((h + x) * Real.exp (-lam)))
      ≤ (5 * x * Real.exp (2 * L ^ 2)) * (C * (2 * x ^ 2 * Real.exp (-lam))) := by
        apply mul_le_mul hA _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh' hel.le) hC.le
    _ = 10 * C * Real.exp (3 * L + 2 * L ^ 2 - lam) := by
        rw [hsplit, ← hx3]
        ring
    _ < 1 := hfin

/-- **Corollary 4.3 (sparsified pseudorandom matching).** Let $r \ge 2$ be an integer and let
$\kappa, \gamma \in (0, 1)$. There is $n_0$ such that the following holds for every $n \ge n_0$. Let
$H$ be an $r$-uniform linear hypergraph on an $n$-element vertex set $V$: every edge has exactly $r$
vertices, and two distinct edges share at most one vertex. Let $D$ be a real number with
$D \ge n^{1/100}$ such that every vertex $v$ has degree $d_H(v)$ (the number of edges containing
$v$) with $|d_H(v) - D| \le \kappa D$. Let $\mathcal F$ be a family of subsets of $V$ with
$|\mathcal F| \le n^{2 \log n}$, where $\log$ is the natural logarithm. Then $H$ has a matching $M$,
a set of pairwise disjoint edges, such that every $S \in \mathcal F$ with $|S| \ge D^{1/20}$
satisfies
$$\bigl| |S \setminus V(M)| - \gamma |S| \bigr| \le 4 \kappa |S|,$$
where $V(M)$ is the set of vertices covered by $M$.

The paper deduces this from a theorem of Ehard, Glock and Joos (its Theorem 4.2); the proof here
follows the direct Rödl nibble route that the paper mentions instead.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Corollary 4.3. -/
theorem cor_4_3 : ErdosFaberLovasz.Cor43Statement := by
  intro r hr2 κ hκ g hg
  obtain ⟨hκ0, hκ1⟩ := hκ
  obtain ⟨hg0, hg1⟩ := hg
  obtain ⟨C, hCpos, hC⟩ := exists_kimVuBound
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  set ε := κ / (100 * r ^ 2) with hεdef
  have hε : 0 < ε := by positivity
  set T := ⌈10 / (κ * ε)⌉₊ with hTdef
  have hT : 10 / (κ * ε) ≤ T := Nat.le_ceil _
  set c₁ := ε ^ 2 * Real.sqrt ((1 - κ) / 2 ^ (T + 1)) / (1024 * r ^ 2) with hc₁
  set c₂ := Real.sqrt κ / (256 * Real.sqrt (1 / κ * r)) with hc₂
  set c₃ := κ / (256 * r) with hc₃
  set c := min c₁ (min c₂ c₃) with hc
  have hc₁0 : 0 < c₁ := by
    have : 0 < Real.sqrt ((1 - κ) / 2 ^ (T + 1)) :=
      Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))
    positivity
  have hc₂0 : 0 < c₂ := by
    have h1 : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ0
    have h2 : 0 < Real.sqrt (1 / κ * r) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hc₃0 : 0 < c₃ := by positivity
  have hc0 : 0 < c := lt_min hc₁0 (lt_min hc₂0 hc₃0)
  have hc1 : c ≤ 1 := by
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    rw [hc₃, div_le_one (by positivity)]
    nlinarith
  set a := Real.sqrt c with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hc0
  have ha1 : a ≤ 1 := Real.sqrt_le_one.2 hc1
  have hasq : a ^ 2 = c := Real.sq_sqrt hc0.le
  have hE1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop
      (2 ^ T / ε ^ 2))
  have hE2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).eventually_ge_atTop (2 / a))
  have hE3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_log_lt ha0 ha1 (Real.log (10 * C)))
  filter_upwards [hE1, hE2, hE3, eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
  intro V _ _ hV H D hH hr hDn hdeg F hF
  have hx0 : (0 : ℝ) < n := by exact_mod_cast hn4
  have hn100 : 1 ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn4) (by norm_num)
  have hD1 : 1 ≤ D := hn100.trans hDn
  have hD0 : 0 < D := by linarith
  set lam := a * D ^ (1 / 80 : ℝ) with hlamdef
  have hD80 : (n : ℝ) ^ (1 / 8000 : ℝ) ≤ D ^ (1 / 80 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hDn (by norm_num : (0 : ℝ) ≤ 1 / 80)
    rwa [← Real.rpow_mul hx0.le, show (1 / 100 : ℝ) * (1 / 80) = 1 / 8000 by norm_num] at h1
  have hlam_ge : a * (n : ℝ) ^ (1 / 8000 : ℝ) ≤ lam := mul_le_mul_of_nonneg_left hD80 ha0.le
  have hlam : 1 < lam := by
    have : 2 ≤ a * (n : ℝ) ^ (1 / 8000 : ℝ) := by
      rw [div_le_iff₀ ha0] at hn2
      linarith
    linarith
  have hlam2 : lam ^ 2 = c * D ^ (1 / 40 : ℝ) := by
    rw [hlamdef, mul_pow, hasq, rpow_eighty_sq hD0.le]
  have hD40 : 0 ≤ D ^ (1 / 40 : ℝ) := Real.rpow_nonneg hD0.le _
  have hD4020 : D ^ (1 / 40 : ℝ) ≤ D ^ (1 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hD20 : D ^ (1 / 20 : ℝ) ≤ D := by
    have := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (1 / 20 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hKV1 : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤
      Real.sqrt (D ^ (1 / 20 : ℝ) * (1 - κ) / 2 ^ (T + 1)) := by
    rw [show D ^ (1 / 20 : ℝ) * (1 - κ) / 2 ^ (T + 1) = D ^ (1 / 20 : ℝ) * ((1 - κ) / 2 ^ (T + 1))
      by ring, sqrt_rpow_mul hD0.le, hlam2]
    have hcc : c ≤ c₁ := min_le_left _ _
    have hk : 1024 * (r : ℝ) ^ 2 / ε ^ 2 * c₁ = Real.sqrt ((1 - κ) / 2 ^ (T + 1)) := by
      rw [hc₁]
      field_simp
    calc 1024 * (r : ℝ) ^ 2 / ε ^ 2 * (c * D ^ (1 / 40 : ℝ))
        ≤ 1024 * (r : ℝ) ^ 2 / ε ^ 2 * (c₁ * D ^ (1 / 40 : ℝ)) := by gcongr
      _ = D ^ (1 / 40 : ℝ) * Real.sqrt ((1 - κ) / 2 ^ (T + 1)) := by rw [← hk]; ring
  have hKV2 : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt (D / 2 ^ T) := by
    refine hKV1.trans (Real.sqrt_le_sqrt ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have h2T : (0 : ℝ) < 2 ^ T := by positivity
    have h1 : D ^ (1 / 20 : ℝ) * (1 - κ) ≤ D * 2 := by
      nlinarith [Real.rpow_nonneg hD0.le (1 / 20 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right h1 h2T.le]
  have hSp1 : 256 * Real.sqrt (1 / κ * r) * lam ^ 2 ≤ Real.sqrt (κ * D ^ (1 / 20 : ℝ)) := by
    rw [mul_comm κ, sqrt_rpow_mul hD0.le, hlam2]
    have hcc : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hk : 256 * Real.sqrt (1 / κ * r) * c₂ = Real.sqrt κ := by
      have h2 : 0 < Real.sqrt (1 / κ * r) := Real.sqrt_pos.2 (by positivity)
      rw [hc₂]
      field_simp
    calc 256 * Real.sqrt (1 / κ * r) * (c * D ^ (1 / 40 : ℝ))
        ≤ 256 * Real.sqrt (1 / κ * r) * (c₂ * D ^ (1 / 40 : ℝ)) := by gcongr
      _ = D ^ (1 / 40 : ℝ) * Real.sqrt κ := by rw [← hk]; ring
  have hSp2 : 256 * r * lam ^ 2 ≤ κ * D ^ (1 / 20 : ℝ) := by
    rw [hlam2]
    have hcc : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hk : 256 * (r : ℝ) * c₃ = κ := by rw [hc₃]; field_simp
    calc 256 * (r : ℝ) * (c * D ^ (1 / 40 : ℝ)) ≤ 256 * r * (c₃ * D ^ (1 / 40 : ℝ)) := by gcongr
      _ = κ * D ^ (1 / 40 : ℝ) := by rw [← hk]; ring
      _ ≤ κ * D ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left hD4020 hκ0.le
  have hHcard : H.card ≤ n ^ 2 := by
    rw [← hV]
    exact card_le_sq_of_isLinear hH fun e he => by rw [hr e he]; exact hr2
  have hcount := count_lt_one hn4 hHcard hF hCpos (lt_of_lt_of_le hn3 hlam_ge)
  rw [← hV] at hcount
  exact cor43_finite hC hCpos.le hr2 hκ0 hκ1 hg0 hg1 hT hlam H D hH hr hdeg F
    (hn1.trans hDn) hKV1 hKV2 hSp1 hSp2 hcount

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
