/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.HammingSpherePacking
public import MathlibExt.InformationTheory.HammingBallVolume

/-! # The asymptotic Hamming bound for arbitrary finite codes

Reference: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
§4.1, (4.1) and Proposition 4.1.1, pp. 73–74; Definition 1.8.1.
-/

public section

namespace MathlibExt.Combinatorics.Coding.HammingSpherePacking

open Finset Real Filter
open MathlibExt.InformationTheory.HammingBallVolume
open scoped Topology

private theorem rate_le_aux {q n d : ℕ} (hq : 2 ≤ q) (hd : 0 < d) (hdn : d ≤ n)
    (C : Finset (Fin n → Fin q)) (hc : C.Nonempty)
    (hsep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d ≤ hammingDist a b) :
    log C.card / (n * log q) ≤ 1 - qaryEntropy q ((((d - 1) / 2 : ℕ) : ℝ) / n) / log q +
      log (n + 1) / (n * log q) := by
  let e := (d - 1) / 2
  have he : 2 * e + 1 ≤ d := by dsimp [e]; omega
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.trans_le hdn
  have hc' : (0 : ℝ) < C.card := by exact_mod_cast hc.card_pos
  have hp := hamming_sphere_packing_bound (t := e) C (by simpa using hq)
    (fun a ha b hb hab ↦ he.trans (hsep a ha b hb hab))
  simp only [Fintype.card_fin] at hp
  have ht : n.choose e * (q - 1) ^ e ≤ ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j :=
    single_le_sum (f := fun j ↦ n.choose j * (q - 1) ^ j) (fun _ _ ↦ Nat.zero_le _) (by simp)
  have hpack := (Nat.mul_le_mul_left C.card ht).trans hp
  have hpack' : (C.card : ℝ) * ((n.choose e : ℝ) * ((q : ℝ) - 1) ^ e) ≤ (q : ℝ) ^ n := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ q by omega)]
    exact_mod_cast hpack
  have hv := choose_mul_pow_ge hq (hd.trans_le hdn) (show e ≤ n by omega)
  have hprod := (mul_le_mul_of_nonneg_left hv hc'.le).trans hpack'
  have hlog := log_le_log (mul_pos hc' (div_pos (exp_pos _) (by positivity))) hprod
  rw [log_mul hc'.ne' (by positivity), log_div (exp_pos _).ne' (by positivity),
    log_exp, log_pow] at hlog
  change log C.card / (n * log q) ≤ 1 - qaryEntropy q ((e : ℝ) / n) / log q + _
  apply (div_le_iff₀ (mul_pos hn (log_pos hq'))).2
  calc log C.card ≤ n * log q - n * qaryEntropy q ((e : ℝ) / n) + log (n + 1) := by linarith
       _ = _ := by field_simp [hn.ne', (log_pos hq').ne']

/-- **Hamming bound with a vanishing rate correction.** Fix an alphabet of size $q\ge 2$.
Let $C_j$ be nonempty codes of lengths $n_j$ tending to infinity. Suppose $1\le d_j\le n_j$
and distinct words of $C_j$ have Hamming distance at least $d_j$. Their rates satisfy
$R_j\le 1-H_q(d_j/(2n_j))+o(1)$, with entropy in base $q$. Neither the rates nor the
relative distances need converge.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §4.1, (4.1), pp. 73–74, for codes of a given relative distance;
the form with varying relative distances and pairwise distance lower bounds is proved here. -/
theorem rate_le_hamming_entropy_moving {q : ℕ} (hq : 2 ≤ q) {n d : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hd : ∀ j, 0 < d j) (hdn : ∀ j, d j ≤ n j)
    (C : ∀ j, Finset (Fin (n j) → Fin q)) (hC : ∀ j, (C j).Nonempty)
    (hsep : ∀ j, ∀ a ∈ C j, ∀ b ∈ C j, a ≠ b → d j ≤ hammingDist a b) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ j, log (C j).card / (n j * log q) ≤
      1 - qaryEntropy q (d j / (2 * (n j : ℝ))) / log q + ε j := by
  let a (j : ℕ) : ℝ := (((d j - 1) / 2 : ℕ) : ℝ) / n j
  let b (j : ℕ) : ℝ := d j / (2 * (n j : ℝ))
  let H := qaryEntropy q
  have hn' : Tendsto (fun j ↦ (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hround (j : ℕ) : a j ∈ Set.Icc 0 1 ∧ b j ∈ Set.Icc 0 1 ∧
      dist (b j) (a j) ≤ (n j : ℝ)⁻¹ := by
    have hp : (0 : ℝ) < n j := by exact_mod_cast (hd j).trans_le (hdn j)
    have hd' : (d j : ℝ) ≤ n j := by exact_mod_cast hdn j
    have h₁ : 2 * (((d j - 1) / 2 : ℕ) : ℝ) ≤ d j := by
      exact_mod_cast (show 2 * ((d j - 1) / 2) ≤ d j by omega)
    have h₂ : (d j : ℝ) ≤ 2 * (((d j - 1) / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show d j ≤ 2 * ((d j - 1) / 2) + 2 by omega)
    dsimp [a, b, Set.mem_Icc]
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ?_⟩
    · apply (div_le_iff₀ hp).2; linarith
    · apply (div_le_iff₀ (by positivity)).2; linarith
    · rw [Real.dist_eq, abs_le]
      constructor <;> field_simp [hp] <;> linarith
  have herr : Tendsto (fun j ↦ dist (H (b j)) (H (a j))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨t, ht, h⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (qaryEntropy_continuous (q := q)).continuousOn) η hη
    filter_upwards [(tendsto_inv_atTop_zero.comp hn').eventually_lt_const ht] with j hj
    obtain ⟨ha, hb, hab⟩ := hround j
    simpa [Real.dist_eq, H] using h _ hb _ ha (hab.trans_lt hj)
  have hcorr : Tendsto (fun j ↦ log ((n j : ℝ) + 1) / (n j * log q)) atTop (𝓝 0) := by
    have hl := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (hn'.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [Function.comp_def, div_div] using hl.div_const (log q)
  refine ⟨fun j ↦ dist (H (b j)) (H (a j)) / log q + log ((n j : ℝ) + 1) / (n j * log q),
    by simpa using (herr.div_const (log q)).add hcorr, fun j ↦ ?_⟩
  have hfin := rate_le_aux hq (hd j) (hdn j) (C j) (hC j) (hsep j)
  change _ ≤ 1 - H (a j) / log q + _ at hfin
  change _ ≤ 1 - H (b j) / log q + _
  have hlog : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hdiff := div_le_div_of_nonneg_right (le_abs_self (H (b j) - H (a j))) hlog
  rw [sub_div] at hdiff
  simp only [Real.dist_eq]
  linarith

/-- **Asymptotic Hamming bound.** Fix an alphabet of size $q\ge 2$. Let $C_j$ be nonempty
codes of lengths $n_j$ tending to infinity, and let $1\le d_j\le n_j$ be a lower bound on
the Hamming distance between distinct words of $C_j$. If the rates tend to $R$ and
$d_j/n_j\to\delta$, then $R\le 1-H_q(\delta/2)$, with entropy in base $q$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Proposition 4.1.1, p. 74, for an infinite family with rate $R$
and relative distance $\delta$ (Definition 1.8.1); the form with pairwise distance lower
bounds whose normalized values tend to $\delta$ is proved here. -/
theorem asymptotic_hamming_bound {q : ℕ} (hq : 2 ≤ q) {n d : ℕ → ℕ} {R δ : ℝ}
    (hn : Tendsto n atTop atTop) (hd : ∀ j, 0 < d j) (hdn : ∀ j, d j ≤ n j)
    (C : ∀ j, Finset (Fin (n j) → Fin q)) (hC : ∀ j, (C j).Nonempty)
    (hsep : ∀ j, ∀ a ∈ C j, ∀ b ∈ C j, a ≠ b → d j ≤ hammingDist a b)
    (hR : Tendsto (fun j ↦ log (C j).card / (n j * log q)) atTop (𝓝 R))
    (hδ : Tendsto (fun j ↦ (d j : ℝ) / n j) atTop (𝓝 δ)) :
    R ≤ 1 - qaryEntropy q (δ / 2) / log q := by
  obtain ⟨ε, hε, h⟩ := rate_le_hamming_entropy_moving hq hn hd hdn C hC hsep
  have hhalf := hδ.div_const 2
  have he := ((qaryEntropy_continuous (q := q)).tendsto (δ / 2)).comp hhalf
  have hu := ((tendsto_const_nhds (x := (1 : ℝ))).sub (he.div_const (log q))).add hε
  apply le_of_tendsto_of_tendsto' hR (by simpa only [add_zero] using hu)
  intro j
  simpa only [Function.comp_apply, div_div, mul_comm (n j : ℝ) 2] using h j

end MathlibExt.Combinatorics.Coding.HammingSpherePacking
