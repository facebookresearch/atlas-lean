/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Constants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sparsified pseudorandom matchings: the finite statement

`cor43_finite` is Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus,
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618, for one
hypergraph, under explicit numerical conditions on the parameters: an `r`-uniform linear
hypergraph whose degrees are all $(1 \pm \kappa) D$ has, for a family `F` of vertex sets, a
matching `M` with $|S \setminus V(M)| = (\gamma \pm 4\kappa)|S|$ for every `S ∈ F` with
$|S| \ge D^{1/20}$. The proof runs `T` rounds of the nibble (`nibble_iterate`) with
$\varepsilon = \kappa/(100 r^2)$ and then deletes each edge of the resulting matching with
probability $\gamma$ (`sparsify`).
-/

@[expose] public section

open Finset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

theorem half_le_capFactor {r : ℕ} (hr2 : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) (hεr : 8 * r * ε ≤ 1) :
    1 / 2 ≤ capFactor r ε := by
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  unfold capFactor
  nlinarith [sq_nonneg (r * ε)]

theorem capFactor_le_one {r : ℕ} (hr2 : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) (hεr : 4 * r ^ 2 * ε ≤ 1) :
    capFactor r ε ≤ 1 := by
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  unfold capFactor
  have h1 : 2 * (r : ℝ) ^ 2 * ε ^ 2 ≤ ε / 2 := by nlinarith
  nlinarith

theorem half_le_weightFactor {r : ℕ} (hr2 : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) (hεr : 8 * r * ε ≤ 1) :
    1 / 2 ≤ weightFactor r ε := by
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  unfold weightFactor
  nlinarith

private theorem half_pow_le_pow {b : ℝ} (hb : 1 / 2 ≤ b) {i T : ℕ} (hi : i ≤ T) :
    1 / 2 ^ T ≤ b ^ i := by
  rw [← one_div_pow]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi).trans
    (pow_le_pow_left₀ (by norm_num) hb i)

private theorem div_two_pow_le {D κ b : ℝ} (hD0 : 0 < D) (hκ : 0 ≤ κ) (hb : 1 / 2 ≤ b) {i T : ℕ}
    (hi : i ≤ T) : D / 2 ^ T ≤ (1 + κ) * D * b ^ i := by
  have h1 := half_pow_le_pow hb hi
  have hb0 : 0 ≤ b ^ i := pow_nonneg (by linarith) i
  calc D / 2 ^ T = D * (1 / 2 ^ T) := by ring
    _ ≤ D * b ^ i := mul_le_mul_of_nonneg_left h1 hD0.le
    _ ≤ (1 + κ) * D * b ^ i := by nlinarith [mul_nonneg hκ (mul_nonneg hD0.le hb0)]

private theorem set_lower {s X y E κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hX : s * ((1 - κ) / (1 + κ)) ≤ X) (hE : E ≤ s) (hE0 : 0 ≤ E) {T : ℕ} (hy : 1 / 2 ^ T ≤ y) :
    E * (1 - κ) / 2 ^ (T + 1) ≤ X * y := by
  have h4 : (1 - κ) / 2 ≤ (1 - κ) / (1 + κ) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have h2T : (0 : ℝ) < 2 ^ T := by positivity
  have hs0 : 0 ≤ s := hE0.trans hE
  have hX0 : 0 ≤ X := le_trans (mul_nonneg hs0 (div_nonneg (by linarith) (by linarith))) hX
  calc E * (1 - κ) / 2 ^ (T + 1) = E * ((1 - κ) / 2) * (1 / 2 ^ T) := by
        rw [pow_succ]; field_simp
    _ ≤ s * ((1 - κ) / (1 + κ)) * (1 / 2 ^ T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hE h4 (by nlinarith) hs0) (by positivity)
    _ ≤ X * y := mul_le_mul hX hy (by positivity) hX0

theorem coverage_lower {s X Z κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hs0 : 0 ≤ s)
    (hX : s * ((1 - κ) / (1 + κ)) ≤ X) (hZ : X * (1 - κ / 5) ≤ Z) : s * (1 - 3 * κ) ≤ Z := by
  have h6 : (1 - 3 * κ) ≤ (1 - κ) / (1 + κ) * (1 - κ / 5) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have h7 : 0 ≤ 1 - κ / 5 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hX h7, mul_le_mul_of_nonneg_left h6 hs0]

theorem final_bound {U c s X g κ : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hU0 : 0 ≤ U)
    (hUc : U + c = s) (hc : s * (1 - 3 * κ) ≤ c) (hX : |X - U - g * c| ≤ κ * s) :
    |X - g * s| ≤ 4 * κ * s := by
  rw [abs_le] at hX ⊢
  constructor <;> nlinarith

variable {C : ℝ}

/-- **Nibble part of Corollary 4.3, finite form.** Let $C \ge 0$ be a constant for which the Kim–Vu
bound holds (the Kim–Vu inequality for polynomials of degree at most $2$ in independent coins, with
constant $C$). Let $r \ge 2$ be an integer, $0 < \kappa < 1$, $\varepsilon = \kappa/(100 r^2)$, $T$
a natural number with $T \ge 10/(\kappa \varepsilon)$ and $\lambda > 1$. Let $H$ be an $r$-uniform
linear hypergraph (every edge has exactly $r$ vertices, and two distinct edges share at most one
vertex) on a finite vertex set $V$, let $D$ be a real number with $|d_H(v) - D| \le \kappa D$ for
every vertex $v$, where $d_H(v)$ is the number of edges containing $v$, and let $\mathcal F$ be a
finite family of subsets of $V$. Suppose that
$$\frac{2^T}{\varepsilon^2} \le D, \qquad \frac{1024 r^2 \lambda^2}{\varepsilon^2} \le
\sqrt{\frac{D^{1/20} (1 - \kappa)}{2^{T+1}}}, \qquad \frac{1024 r^2 \lambda^2}{\varepsilon^2} \le
\sqrt{\frac{D}{2^T}}$$
and $(2|V| + 3|\mathcal F|)\, C \exp\bigl(-\lambda + \log(|H| + |V|)\bigr) < 1$. Then $H$ has a
matching $M_0$ (a set of pairwise disjoint edges) such that $|S \cap V(M_0)| \ge (1 - 3\kappa)|S|$
for every $S \in \mathcal F$ with $|S| \ge D^{1/20}$, where $V(M_0)$ is the set of vertices covered
by $M_0$.

This is the first step of the proof given here of Corollary 4.3 of Kang, Kelly, Kühn, Methuku and
Osthus, by a direct Rödl nibble; it takes the place of the theorem of Ehard, Glock and Joos (Theorem
4.2 of the paper) and is derived here, not stated in the paper. -/
theorem cor43_nibble (hC : KimVuBound C) (hC0 : 0 ≤ C) {r : ℕ} (hr2 : 2 ≤ r) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) {T : ℕ} (hT : 10 / (κ * (κ / (100 * r ^ 2))) ≤ T) {lam : ℝ}
    (hlam : 1 < lam) {V : Type} [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (D : ℝ)
    (hH : IsLinear H) (hr : ∀ e ∈ H, e.card = r) (hdeg : ∀ v, |(degree H v : ℝ) - D| ≤ κ * D)
    (F : Finset (Finset V)) (hD1 : 2 ^ T / (κ / (100 * r ^ 2)) ^ 2 ≤ D)
    (hKV1 : 1024 * r ^ 2 / (κ / (100 * r ^ 2)) ^ 2 * lam ^ 2 ≤
      Real.sqrt (D ^ (1 / 20 : ℝ) * (1 - κ) / 2 ^ (T + 1)))
    (hKV2 : 1024 * r ^ 2 / (κ / (100 * r ^ 2)) ^ 2 * lam ^ 2 ≤ Real.sqrt (D / 2 ^ T))
    (hcount : (2 * Fintype.card V + 3 * F.card : ℝ) *
      (C * Real.exp (-lam + Real.log (H.card + Fintype.card V))) < 1) :
    ∃ M₀ ⊆ H, (M₀ : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ S ∈ F, D ^ (1 / 20 : ℝ) ≤ (S.card : ℝ) →
        (S.card : ℝ) * (1 - 3 * κ) ≤ ((S ∩ M₀.biUnion id).card : ℝ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  set ε := κ / (100 * r ^ 2) with hεdef
  have hε : 0 < ε := by positivity
  have hεr : ε * (100 * r ^ 2) = κ := by rw [hεdef]; field_simp
  have h8 : 8 * r * ε ≤ 1 := by nlinarith
  have hεr8 : ε ≤ 1 / (8 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have h2T : (0 : ℝ) < 2 ^ T := by positivity
  have hD1' : 1 ≤ D := by
    refine le_trans ?_ hD1
    rw [le_div_iff₀ hε2]
    have : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
    nlinarith
  have hD0 : 0 < D := by linarith
  have hD₀0 : 0 < (1 + κ) * D := by positivity
  have hdegU : ∀ v, (degree H v : ℝ) ≤ (1 + κ) * D := fun v => by
    have := (abs_le.1 (hdeg v)).2
    linarith
  have hβ2 := half_le_capFactor hr2 hε h8
  have hβ0 : 0 < capFactor r ε := by linarith
  have hratio : 1 / 2 ≤ weightFactor r ε / capFactor r ε := by
    rw [le_div_iff₀ hβ0]
    nlinarith [half_le_weightFactor hr2 hε h8, capFactor_le_one hr2 hε (by nlinarith)]
  set F' := F.filter fun S => D ^ (1 / 20 : ℝ) ≤ (S.card : ℝ) with hF'
  have hF'card : (F'.card : ℝ) ≤ F.card := by exact_mod_cast card_filter_le _ _
  have hΨ : ∀ S, (S.card : ℝ) * ((1 - κ) / (1 + κ)) ≤ setWeight H S / ((1 + κ) * D) := by
    intro S
    rw [le_div_iff₀ hD₀0]
    have h0 : (S.card : ℝ) * ((1 - κ) * D) ≤ setWeight H S := by
      rw [setWeight_eq_sum_degree, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v _ => by have := (abs_le.1 (hdeg v)).1; linarith
    have h1 : (S.card : ℝ) * ((1 - κ) / (1 + κ)) * ((1 + κ) * D) =
        (S.card : ℝ) * ((1 - κ) * D) := by field_simp
    linarith
  have hsplit : ∀ S (j : ℕ), setWeight H S * weightFactor r ε ^ j /
      ((1 + κ) * D * capFactor r ε ^ j) =
      setWeight H S / ((1 + κ) * D) * (weightFactor r ε / capFactor r ε) ^ j := by
    intro S j
    rw [div_pow]
    field_simp
  obtain ⟨-, M₀, -, hM₀H, hM₀pd, -, -, -, hcov⟩ := nibble_iterate hC hC0 hH hr2 hr hε hεr8 hlam
    hdegU F' T
    (fun i hi => by
      refine le_trans ?_ (div_two_pow_le hD0 hκ0.le hβ2 hi.le)
      rw [le_div_iff₀ h2T]
      rw [div_le_iff₀ hε2] at hD1
      rw [div_mul_eq_mul_div, div_le_iff₀ hε2]
      linarith)
    (fun i hi => hKV2.trans (Real.sqrt_le_sqrt (div_two_pow_le hD0 hκ0.le hβ2 hi.le)))
    (fun S hS i hi => by
      refine hKV1.trans (Real.sqrt_le_sqrt ?_)
      rw [hsplit]
      exact set_lower hκ0 hκ1 (hΨ S) (mem_filter.1 hS).2
        (Real.rpow_nonneg hD0.le _) (half_pow_le_pow hratio hi.le))
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [hF'card])
      (mul_nonneg hC0 (Real.exp_pos _).le)) hcount) T le_rfl
  refine ⟨M₀, hM₀H, hM₀pd, fun S hS hSc => ?_⟩
  have hSF' : S ∈ F' := mem_filter.2 ⟨hS, hSc⟩
  have h1 := hcov S hSF'
  simp_rw [hsplit] at h1
  rw [← mul_sum] at h1
  have hΨ0 : 0 ≤ setWeight H S / ((1 + κ) * D) := div_nonneg (setWeight_nonneg H S) hD₀0.le
  have h2 := coverage_sum_ge hr2 hκ0 hκ1 hT
  refine coverage_lower hκ0 hκ1 (Nat.cast_nonneg _) (hΨ S) ?_
  calc setWeight H S / ((1 + κ) * D) * (1 - κ / 5)
      ≤ setWeight H S / ((1 + κ) * D) * (ε * (1 - (r + 2) * ε) *
          ∑ j ∈ range T, (weightFactor r ε / capFactor r ε) ^ j) :=
        mul_le_mul_of_nonneg_left h2 hΨ0
    _ = ε * (1 - (r + 2) * ε) * (setWeight H S / ((1 + κ) * D) *
          ∑ j ∈ range T, (weightFactor r ε / capFactor r ε) ^ j) := by ring
    _ ≤ _ := h1

/-- **Corollary 4.3, finite form.** Let $C \ge 0$ be a constant for which the Kim–Vu bound holds
(the Kim–Vu inequality for polynomials of degree at most $2$ in independent coins, with constant
$C$). Let $r \ge 2$ be an integer, $0 < \kappa < 1$, $0 < \gamma < 1$,
$\varepsilon = \kappa/(100 r^2)$, $T$ a natural number with $T \ge 10/(\kappa \varepsilon)$ and
$\lambda > 1$. Let $H$ be an $r$-uniform linear hypergraph (every edge has exactly $r$ vertices, and
two distinct edges share at most one vertex) on a finite vertex set $V$, let $D$ be a real number
with $|d_H(v) - D| \le \kappa D$ for every vertex $v$, where $d_H(v)$ is the number of edges
containing $v$, and let $\mathcal F$ be a finite family of subsets of $V$. Suppose that
$$\frac{2^T}{\varepsilon^2} \le D, \qquad \frac{1024 r^2 \lambda^2}{\varepsilon^2} \le
\sqrt{\frac{D^{1/20} (1 - \kappa)}{2^{T+1}}}, \qquad \frac{1024 r^2 \lambda^2}{\varepsilon^2} \le
\sqrt{\frac{D}{2^T}},$$
$$256 \sqrt{r/\kappa}\, \lambda^2 \le \sqrt{\kappa D^{1/20}}, \qquad 256 r \lambda^2 \le \kappa
D^{1/20}$$
and $(2|V| + 3|\mathcal F|)\, C \exp\bigl(-\lambda + \log(|H| + |V|)\bigr) < 1$. Then $H$ has a
matching $M$ (a set of pairwise disjoint edges) such that
$$\bigl| |S \setminus V(M)| - \gamma |S| \bigr| \le 4 \kappa |S|$$
for every $S \in \mathcal F$ with $|S| \ge D^{1/20}$, where $V(M)$ is the set of vertices covered by
$M$.

The conclusion is that of Corollary 4.3 of Kang, Kelly, Kühn, Methuku and Osthus; the explicit
numerical conditions in place of "$n$ sufficiently large" are derived here, by a direct Rödl nibble
followed by a random deletion of matching edges, a route the paper mentions but does not follow.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Corollary 4.3. -/
theorem cor43_finite (hC : KimVuBound C) (hC0 : 0 ≤ C) {r : ℕ} (hr2 : 2 ≤ r) {κ g : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hg0 : 0 < g) (hg1 : g < 1) {T : ℕ}
    (hT : 10 / (κ * (κ / (100 * r ^ 2))) ≤ T) {lam : ℝ} (hlam : 1 < lam)
    {V : Type} [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (D : ℝ) (hH : IsLinear H)
    (hr : ∀ e ∈ H, e.card = r) (hdeg : ∀ v, |(degree H v : ℝ) - D| ≤ κ * D)
    (F : Finset (Finset V))
    (hD1 : 2 ^ T / (κ / (100 * r ^ 2)) ^ 2 ≤ D)
    (hKV1 : 1024 * r ^ 2 / (κ / (100 * r ^ 2)) ^ 2 * lam ^ 2 ≤
      Real.sqrt (D ^ (1 / 20 : ℝ) * (1 - κ) / 2 ^ (T + 1)))
    (hKV2 : 1024 * r ^ 2 / (κ / (100 * r ^ 2)) ^ 2 * lam ^ 2 ≤ Real.sqrt (D / 2 ^ T))
    (hSp1 : 256 * Real.sqrt (1 / κ * r) * lam ^ 2 ≤ Real.sqrt (κ * D ^ (1 / 20 : ℝ)))
    (hSp2 : 256 * r * lam ^ 2 ≤ κ * D ^ (1 / 20 : ℝ))
    (hcount : (2 * Fintype.card V + 3 * F.card : ℝ) *
      (C * Real.exp (-lam + Real.log (H.card + Fintype.card V))) < 1) :
    ∃ M ⊆ H, (M : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ S ∈ F, D ^ (1 / 20 : ℝ) ≤ (S.card : ℝ) →
        |((S \ M.biUnion id).card : ℝ) - g * S.card| ≤ 4 * κ * S.card := by
  obtain ⟨M₀, hM₀H, hM₀pd, hcovS⟩ := cor43_nibble hC hC0 hr2 hκ0 hκ1 hT hlam H D hH hr hdeg F
    hD1 hKV1 hKV2 hcount
  set F' := F.filter fun S => D ^ (1 / 20 : ℝ) ≤ (S.card : ℝ) with hF'
  have hF'card : (F'.card : ℝ) ≤ F.card := by exact_mod_cast card_filter_le _ _
  have hlogM : Real.log M₀.card ≤ Real.log (H.card + Fintype.card V) := by
    rcases Nat.eq_zero_or_pos M₀.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact_mod_cast Real.log_natCast_nonneg (H.card + Fintype.card V)
    · refine Real.log_le_log (by exact_mod_cast hpos) ?_
      exact_mod_cast (card_le_card hM₀H).trans (Nat.le_add_right _ _)
  have hq : 0 ≤ C * Real.exp (-lam + Real.log M₀.card) := mul_nonneg hC0 (Real.exp_pos _).le
  have hcount' : (F'.card : ℝ) * (C * Real.exp (-lam + Real.log M₀.card)) < 1 := by
    refine lt_of_le_of_lt ?_ hcount
    calc (F'.card : ℝ) * (C * Real.exp (-lam + Real.log M₀.card))
        ≤ (2 * Fintype.card V + 3 * F.card : ℝ) * (C * Real.exp (-lam + Real.log M₀.card)) :=
          mul_le_mul_of_nonneg_right
            (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]) hq
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by linarith)) hC0) (by positivity)
  obtain ⟨M, hMM₀, hM⟩ := sparsify hC hM₀pd (r := r) (by omega)
    (fun e he => (hr e (hM₀H he)).le) hg0.le hg1.le hκ0 hlam F'
    (fun S hS => hSp1.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (mem_filter.1 hS).2 hκ0.le)))
    (fun S hS => hSp2.trans (mul_le_mul_of_nonneg_left (mem_filter.1 hS).2 hκ0.le)) hcount'
  refine ⟨M, hMM₀.trans hM₀H, hM₀pd.subset (coe_subset.2 hMM₀), fun S hS hSc => ?_⟩
  have hSF' : S ∈ F' := mem_filter.2 ⟨hS, hSc⟩
  have h3 : ((S \ M₀.biUnion id).card : ℝ) + ((S ∩ M₀.biUnion id).card : ℝ) = S.card := by
    exact_mod_cast card_sdiff_add_card_inter S (M₀.biUnion id)
  exact final_bound hg0 hg1 (Nat.cast_nonneg _) h3 (hcovS S hS hSc) (hM S hSF')

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
