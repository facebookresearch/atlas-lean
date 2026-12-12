/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.Defs
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The `ℓ₂` update

Lemma 4.8, Lemma 4.9 and Proposition 4.7 of the paper: one random averaging step strictly
decreases the `ℓ₂`-norm when the function has a cluster of spikes.

The proof of Proposition 4.7 follows the paper with explicit constants `C = 1024`, `c = 1/2`. The
level `a` comes from a pigeonhole over `⌊μ⁻²⌋` bands (`exists_sparse_level`); the interval
starting at each high point ends just before the first prefix with too many low values
(`exists_interval_length`), and a greedy choice yields disjoint intervals covering the high points
(`exists_disjoint_cover`). Lemma 4.9 on each good interval and Markov's inequality bound the bad
shifts, and Lemma 4.8 gives the decrease for the remaining ones.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

/-- **Lemma 4.8 of the paper.** If `|f t - g t| ≥ κ ≥ 0` at `k` or more points `t`, then
`‖p f + (1 - p) g‖₂² ≤ p ‖f‖₂² + (1 - p) ‖g‖₂² - p (1 - p) κ² k`. -/
private theorem tsum_sq_convex_le {f g : ℤ → ℝ} (hf : Summable fun t => f t ^ 2)
    (hg : Summable fun t => g t ^ 2) {p κ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hκ : 0 ≤ κ) {k : ℕ}
    (hk : ∃ s : Finset ℤ, k ≤ #s ∧ ∀ t ∈ s, κ ≤ |f t - g t|) :
    ∑' t, (p * f t + (1 - p) * g t) ^ 2 ≤
      p * ∑' t, f t ^ 2 + (1 - p) * ∑' t, g t ^ 2 - p * (1 - p) * κ ^ 2 * k := by
  obtain ⟨s, hks, hs⟩ := hk
  have hd : Summable fun t => (f t - g t) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_) ((hf.add hg).mul_left 2)
    nlinarith [sq_nonneg (f t + g t)]
  have hid : ∀ t, (p * f t + (1 - p) * g t) ^ 2 =
      p * f t ^ 2 + (1 - p) * g t ^ 2 - p * (1 - p) * (f t - g t) ^ 2 := fun t => by ring
  simp_rw [hid]
  rw [((hf.mul_left p).add (hg.mul_left (1 - p))).tsum_sub (hd.mul_left _),
    (hf.mul_left p).tsum_add (hg.mul_left (1 - p)), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have h1 : (k : ℝ) * κ ^ 2 ≤ ∑' t, (f t - g t) ^ 2 := by
    calc (k : ℝ) * κ ^ 2 ≤ #s * κ ^ 2 := by gcongr
      _ = ∑ t ∈ s, κ ^ 2 := by simp
      _ ≤ ∑ t ∈ s, (f t - g t) ^ 2 := by
          refine sum_le_sum fun t ht => ?_
          calc κ ^ 2 ≤ |f t - g t| ^ 2 := by gcongr; exact hs t ht
            _ = _ := sq_abs _
      _ ≤ ∑' t, (f t - g t) ^ 2 := hd.sum_le_tsum s (fun t _ => sq_nonneg _)
  have hpq : 0 ≤ p * (1 - p) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hpq]

/-- A nonnegative summable function on `ℤ` is square-summable. -/
private lemma summable_sq_of_nonneg {g : ℤ → ℝ} (h0 : ∀ t, 0 ≤ g t) (hg : Summable g) :
    Summable fun t => g t ^ 2 := by
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_) (hg.mul_left (∑' s, g s))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hg.le_tsum t (fun s _ => h0 s)) (h0 t)

open Classical in
/-- Lemma 4.9 for the shifts `y` in one window of `k` consecutive integers: at most `18 δ k` of
them are bad. Here `m` separates the values of `f` on `I₁` from those on `I₃`. -/
private lemma card_window_le {f g : ℤ → ℝ} {δ κ : ℝ} (hδ : 0 < δ) (a : ℤ) (k : ℕ) (hk : 0 < k)
    (I₁ I₂ I₃ : Finset ℤ) (hcover : I₁ ∪ I₂ ∪ I₃ = Ico a (a + k))
    (hI₃ : δ * k / 2 ≤ #I₃ ∧ (#I₃ : ℝ) ≤ δ * k) (hI₂ : (#I₂ : ℝ) ≤ δ * k) (m : ℝ)
    (hm₁ : ∀ t ∈ I₁, m + κ / 2 ≤ f t) (hm₃ : ∀ t ∈ I₃, f t + κ / 2 ≤ m) (w : ℤ) :
    (#{y ∈ Ico w (w + k) | (#{t ∈ Ico a (a + k) | κ / 2 ≤ |f t - g (t + y)|} : ℝ) <
        δ * k / 4} : ℝ) ≤ 18 * δ * k := by
  set I := Ico a (a + (k : ℤ)) with hI
  set B := {y ∈ Ico w (w + k) | (#{t ∈ I | κ / 2 ≤ |f t - g (t + y)|} : ℝ) < δ * k / 4} with hB
  have hδk : 0 < δ * k := by positivity
  have hI₃I : I₃ ⊆ I := hcover ▸ subset_union_right
  -- Claim 1: few low values of `g (· + y)` on `I`.
  have hlowI : ∀ y ∈ B, (#{t ∈ I | g (t + y) ≤ m} : ℝ) ≤ 9 * δ * k / 4 := by
    intro y hy
    rw [hB, mem_filter] at hy
    have hsub : {t ∈ I | g (t + y) ≤ m} ⊆
        {t ∈ I | κ / 2 ≤ |f t - g (t + y)|} ∪ I₂ ∪ I₃ := by
      intro t ht
      rw [mem_filter] at ht
      have htI := ht.1
      rw [← hcover] at htI
      simp only [mem_union, mem_filter] at htI ⊢
      rcases htI with (h1 | h2) | h3
      · have := hm₁ t h1
        exact Or.inl (Or.inl ⟨ht.1, le_trans (by linarith [ht.2]) (le_abs_self _)⟩)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    have := card_le_card hsub
    have h2 := card_union_le ({t ∈ I | κ / 2 ≤ |f t - g (t + y)|} ∪ I₂) I₃
    have h3 := card_union_le {t ∈ I | κ / 2 ≤ |f t - g (t + y)|} I₂
    have : (#{t ∈ I | g (t + y) ≤ m} : ℝ) ≤
        #{t ∈ I | κ / 2 ≤ |f t - g (t + y)|} + #I₂ + #I₃ := by exact_mod_cast (by omega)
    linarith [hy.2, hI₃.2]
  -- Claim 2: many low values of `g (· + y)` on `I₃`.
  have hlow3 : ∀ y ∈ B, δ * k / 4 ≤ (#{t ∈ I₃ | g (t + y) ≤ m} : ℝ) := by
    intro y hy
    rw [hB, mem_filter] at hy
    have hsub : {t ∈ I₃ | ¬ g (t + y) ≤ m} ⊆ {t ∈ I | κ / 2 ≤ |f t - g (t + y)|} := by
      intro t ht
      rw [mem_filter] at ht ⊢
      refine ⟨hI₃I ht.1, ?_⟩
      have := hm₃ t ht.1
      rw [abs_sub_comm]
      exact le_trans (by linarith [not_le.1 ht.2]) (le_abs_self _)
    have h1 := card_le_card hsub
    have h2 := card_filter_add_card_filter_not (s := I₃) (fun t => g (t + y) ≤ m)
    have : (#I₃ : ℝ) ≤ #{t ∈ I₃ | g (t + y) ≤ m} + #{t ∈ I | κ / 2 ≤ |f t - g (t + y)|} := by
      exact_mod_cast (by omega)
    linarith [hy.2, hI₃.1]
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · rw [hBe, card_empty, Nat.cast_zero]
    positivity
  set y₀ := B.min' hBne
  set y₁ := B.max' hBne
  have hy₀ : y₀ ∈ B := B.min'_mem hBne
  have hy₁ : y₁ ∈ B := B.max'_mem hBne
  have hy₀w : w ≤ y₀ := (mem_Ico.1 (mem_filter.1 hy₀).1).1
  have hy₁w : y₁ < w + k := (mem_Ico.1 (mem_filter.1 hy₁).1).2
  set Lset := ({t ∈ I | g (t + y₀) ≤ m}.image (· + y₀)) ∪
    ({t ∈ I | g (t + y₁) ≤ m}.image (· + y₁)) with hLset
  have hLcard : (#Lset : ℝ) ≤ 9 * δ * k / 2 := by
    have h1 : #Lset ≤ #({t ∈ I | g (t + y₀) ≤ m}.image (· + y₀)) +
        #({t ∈ I | g (t + y₁) ≤ m}.image (· + y₁)) := hLset ▸ card_union_le _ _
    have h2 := card_image_le (s := {t ∈ I | g (t + y₀) ≤ m}) (f := (· + y₀))
    have h3 := card_image_le (s := {t ∈ I | g (t + y₁) ≤ m}) (f := (· + y₁))
    have : (#Lset : ℝ) ≤ #{t ∈ I | g (t + y₀) ≤ m} + #{t ∈ I | g (t + y₁) ≤ m} := by
      exact_mod_cast (by omega)
    linarith [hlowI y₀ hy₀, hlowI y₁ hy₁]
  have hmaps : ∀ y ∈ B, ∀ t ∈ I₃, g (t + y) ≤ m → t + y ∈ Lset := by
    intro y hy t ht hg
    have hty := mem_Ico.1 (hI₃I ht)
    have hyy₀ : y₀ ≤ y := B.min'_le y hy
    have hyy₁ : y ≤ y₁ := B.le_max' y hy
    rw [hLset, mem_union, mem_image, mem_image]
    obtain ⟨hta, htb⟩ := hty
    by_cases hc : t + y < a + k + y₀
    · left
      refine ⟨t + y - y₀, ?_, by ring⟩
      rw [mem_filter, mem_Ico]
      refine ⟨⟨by linarith, by linarith⟩, by rwa [sub_add_cancel]⟩
    · right
      replace hc := not_lt.1 hc
      refine ⟨t + y - y₁, ?_, by ring⟩
      rw [mem_filter, mem_Ico]
      refine ⟨⟨by linarith, by linarith⟩, by rwa [sub_add_cancel]⟩
  -- Double counting of the pairs `(y, t) ∈ B × I₃` with `g (t + y) ≤ m`.
  have hswap : ∑ y ∈ B, #{t ∈ I₃ | g (t + y) ≤ m} = ∑ t ∈ I₃, #{y ∈ B | g (t + y) ≤ m} := by
    simp only [card_filter]
    exact sum_comm
  have hcol : ∀ t ∈ I₃, #{y ∈ B | g (t + y) ≤ m} ≤ #Lset := by
    intro t ht
    refine card_le_card_of_injOn (fun y => t + y) (fun y hy => ?_) (fun y₁ _ y₂ _ h => ?_)
    · rw [coe_filter] at hy
      exact hmaps y hy.1 t ht hy.2
    · simpa using h
  have hupper : ∑ t ∈ I₃, #{y ∈ B | g (t + y) ≤ m} ≤ #I₃ * #Lset := by
    simpa using sum_le_card_nsmul I₃ _ _ hcol
  have hlower : (#B : ℝ) * (δ * k / 4) ≤ ∑ y ∈ B, (#{t ∈ I₃ | g (t + y) ≤ m} : ℝ) := by
    simpa using card_nsmul_le_sum B (fun y => (#{t ∈ I₃ | g (t + y) ≤ m} : ℝ)) _ hlow3
  have hmain : (#B : ℝ) * (δ * k / 4) ≤ (δ * k) * (9 * δ * k / 2) := by
    calc (#B : ℝ) * (δ * k / 4) ≤ ∑ y ∈ B, (#{t ∈ I₃ | g (t + y) ≤ m} : ℝ) := hlower
      _ = ((∑ y ∈ B, #{t ∈ I₃ | g (t + y) ≤ m} : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((#I₃ * #Lset : ℕ) : ℝ) := by rw [hswap]; exact_mod_cast hupper
      _ = (#I₃ : ℝ) * #Lset := by push_cast; ring
      _ ≤ (δ * k) * (9 * δ * k / 2) := by
          gcongr
          · exact hI₃.2
  nlinarith

open Classical in
/-- **Lemma 4.9 of the paper.** Let `I = [a, a + k)` be covered by `I₁ ∪ I₂ ∪ I₃` (the sets need
not be disjoint), where `δ k / 2 ≤ |I₃| ≤ δ k`, `|I₂| ≤ δ k` and `f` exceeds its values on `I₃` by
at least `κ` on `I₁`. Then among `l ≥ k` consecutive shifts `y`, at most `64 δ l` are such that
`|f t - g (t + y)| ≥ κ / 2` holds for fewer than `δ k / 4` points `t ∈ I`. -/
private theorem card_shift_close_le {f g : ℤ → ℝ} {δ κ : ℝ} (hδ : 0 < δ) (a : ℤ) (k : ℕ)
    (I₁ I₂ I₃ : Finset ℤ) (hcover : I₁ ∪ I₂ ∪ I₃ = Ico a (a + k))
    (hI₃ : δ * k / 2 ≤ #I₃ ∧ (#I₃ : ℝ) ≤ δ * k) (hI₂ : (#I₂ : ℝ) ≤ δ * k)
    (hgap : ∀ t₁ ∈ I₁, ∀ t₃ ∈ I₃, κ + f t₃ ≤ f t₁) (j : ℤ) (l : ℕ) (hl : k ≤ l) :
    (#{y ∈ Ico j (j + l) | (#{t ∈ Ico a (a + k) | κ / 2 ≤ |f t - g (t + y)|} : ℝ) <
        δ * k / 4} : ℝ) ≤ 64 * δ * l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [filter_eq_empty_iff.2 (fun y _ => by simp)]
    simp only [card_empty, Nat.cast_zero]
    positivity
  have hne : I₃.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #I₃ := lt_of_lt_of_le (by positivity) hI₃.1
    exact_mod_cast this
  obtain ⟨t₀, ht₀, hmax⟩ := exists_max_image I₃ f hne
  have hm₁ : ∀ t ∈ I₁, (f t₀ + κ / 2) + κ / 2 ≤ f t := fun t ht => by
    linarith [hgap t ht t₀ ht₀]
  have hm₃ : ∀ t ∈ I₃, f t + κ / 2 ≤ f t₀ + κ / 2 := fun t ht => by
    linarith [hmax t ht]
  set M := l / k + 1 with hM
  have hsub : {y ∈ Ico j (j + l) | (#{t ∈ Ico a (a + k) | κ / 2 ≤ |f t - g (t + y)|} : ℝ) <
        δ * k / 4} ⊆ (range M).biUnion (fun i => {y ∈ Ico (j + (i * k : ℕ)) (j + (i * k : ℕ) + k) |
          (#{t ∈ Ico a (a + k) | κ / 2 ≤ |f t - g (t + y)|} : ℝ) < δ * k / 4}) := by
    intro y hy
    rw [mem_filter, mem_Ico] at hy
    obtain ⟨⟨h1, h2⟩, hP⟩ := hy
    obtain ⟨d, rfl⟩ := Int.le.dest h1
    have hdl : d < l := by omega
    rw [mem_biUnion]
    refine ⟨d / k, ?_, ?_⟩
    · rw [mem_range, hM]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hdl.le)
    · rw [mem_filter, mem_Ico]
      refine ⟨⟨?_, ?_⟩, hP⟩
      · have := Nat.div_mul_le_self d k
        have : ((d / k * k : ℕ) : ℤ) ≤ d := by exact_mod_cast this
        linarith
      · have := Nat.lt_div_mul_add (a := d) hk
        have : (d : ℤ) < ((d / k * k : ℕ) : ℤ) + k := by exact_mod_cast this
        linarith
  have hMk : M * k ≤ 2 * l := by
    rw [hM, add_mul, one_mul]
    have := Nat.div_mul_le_self l k
    omega
  calc (#{y ∈ Ico j (j + l) | (#{t ∈ Ico a (a + k) | κ / 2 ≤ |f t - g (t + y)|} : ℝ) <
        δ * k / 4} : ℝ)
      ≤ (#((range M).biUnion (fun i => {y ∈ Ico (j + (i * k : ℕ)) (j + (i * k : ℕ) + k) |
          (#{t ∈ Ico a (a + k) | κ / 2 ≤ |f t - g (t + y)|} : ℝ) < δ * k / 4})) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ i ∈ range M, (#{y ∈ Ico (j + (i * k : ℕ)) (j + (i * k : ℕ) + k) |
          (#{t ∈ Ico a (a + k) | κ / 2 ≤ |f t - g (t + y)|} : ℝ) < δ * k / 4} : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ i ∈ range M, 18 * δ * k := by
        refine sum_le_sum fun i _ => ?_
        exact card_window_le hδ a k hk I₁ I₂ I₃ hcover hI₃ hI₂ _ hm₁ hm₃ _
    _ = 18 * δ * (M * k : ℕ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 18 * δ * (2 * l : ℕ) := by gcongr
    _ ≤ 64 * δ * l := by push_cast; nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]


open Classical in
/-- Choice of the level `a` in the proof of Proposition 4.7: some band `(a, 2^{μ²} a]` with
`4R ≤ a` and `2^{μ²} a ≤ 8R` contains at most `2 μ² |S|` of the values of `g` on `S`. -/
private lemma exists_sparse_level {R μ : ℝ} (hR : 0 < R) (hμ₀ : 0 < μ) (hμ : μ ≤ 1 / 64)
    (g : ℤ → ℝ) (S : Finset ℤ) :
    ∃ a : ℝ, 4 * R ≤ a ∧ (2 : ℝ) ^ (μ ^ 2) * a ≤ 8 * R ∧
      (#{t ∈ S | a < g t ∧ g t ≤ (2 : ℝ) ^ (μ ^ 2) * a} : ℝ) ≤ 2 * μ ^ 2 * #S := by
  set r : ℝ := (2 : ℝ) ^ (μ ^ 2) with hr
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two (by positivity)
  set M := ⌊1 / μ ^ 2⌋₊ with hM
  have hμ2 : μ ^ 2 ≤ 1 / 4096 := by
    have := pow_le_pow_left₀ hμ₀.le hμ 2
    norm_num at this ⊢
    linarith
  have hinv : μ ^ 2 * (1 / μ ^ 2) = 1 := by field_simp
  have hx : 4096 ≤ 1 / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hMlt : 1 / μ ^ 2 < M + 1 := Nat.lt_floor_add_one _
  have hMle : (M : ℝ) ≤ 1 / μ ^ 2 := Nat.floor_le (by positivity)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  have hinvM : 1 / (M : ℝ) ≤ 2 * μ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hrM : r ^ M ≤ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ (μ ^ 2 * M) ≤ 2 ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith [sq_nonneg μ]
      _ = 2 := Real.rpow_one 2
  set X : ℕ → Finset ℤ := fun i => {t ∈ S | 4 * R * r ^ i < g t ∧ g t ≤ r * (4 * R * r ^ i)}
    with hX
  have key : ∀ i i', i < i' → Disjoint (X i) (X i') := by
    intro i i' hlt
    simp only [hX]
    rw [disjoint_filter]
    intro t _ h1 h2
    have : r * (4 * R * r ^ i) ≤ 4 * R * r ^ i' := by
      calc r * (4 * R * r ^ i) = 4 * R * r ^ (i + 1) := by ring
        _ ≤ 4 * R * r ^ i' := by gcongr; exacts [hr1.le, hlt]
    linarith [h1.2, h2.1]
  have hdisj : ((range M : Finset ℕ) : Set ℕ).PairwiseDisjoint X := by
    intro i _ i' _ hii'
    rcases lt_or_gt_of_ne hii' with h | h
    · exact key i i' h
    · exact (key i' i h).symm
  have hsum : ∑ i ∈ range M, (#(X i) : ℝ) ≤ #S := by
    have hsub : (range M).biUnion X ⊆ S := biUnion_subset.2 fun i _ => filter_subset _ _
    have h2 := card_le_card hsub
    rw [card_biUnion hdisj] at h2
    exact_mod_cast h2
  obtain ⟨i, hi, hXi⟩ : ∃ i ∈ range M, (#(X i) : ℝ) ≤ #S / M := by
    apply exists_le_of_sum_le (nonempty_range_iff.2 hMpos.ne')
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    exact hsum
  refine ⟨4 * R * r ^ i, ?_, ?_, ?_⟩
  · have := one_le_pow₀ (n := i) hr1.le
    nlinarith
  · calc r * (4 * R * r ^ i) = 4 * R * r ^ (i + 1) := by ring
      _ ≤ 4 * R * r ^ M := by gcongr; exacts [hr1.le, mem_range.1 hi]
      _ ≤ 4 * R * 2 := by gcongr
      _ = 8 * R := by ring
  · calc (#(X i) : ℝ) ≤ #S / M := hXi
      _ = #S * (1 / M) := by ring
      _ ≤ #S * (2 * μ ^ 2) := by gcongr
      _ = 2 * μ ^ 2 * #S := by ring

/-- Greedy construction of the intervals in the proof of Proposition 4.7: if `L t ≥ 1` on `H`,
then some of the intervals `[t, t + L t)` with `t ∈ H` are pairwise disjoint and cover `H`. -/
private lemma exists_disjoint_cover (L : ℤ → ℕ) (H : Finset ℤ) (hL : ∀ t ∈ H, 1 ≤ L t) :
    ∃ T ⊆ H, (T : Set ℤ).PairwiseDisjoint (fun t => Ico t (t + L t)) ∧
      ∀ h ∈ H, ∃ t ∈ T, h ∈ Ico t (t + L t) := by
  induction H using Finset.strongInduction with
  | H H ih =>
    rcases H.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    have ht₀ : H.min' hne ∈ H := H.min'_mem hne
    obtain ⟨T', hT'H, hT'd, hT'c⟩ := ih {h ∈ H | H.min' hne + L (H.min' hne) ≤ h}
      (filter_ssubset.2 ⟨_, ht₀, by have := hL _ ht₀; omega⟩)
      (fun t ht => hL t (filter_subset _ _ ht))
    refine ⟨insert (H.min' hne) T', insert_subset ht₀ (hT'H.trans (filter_subset _ _)), ?_, ?_⟩
    · rw [coe_insert]
      refine hT'd.insert fun t ht _ => ?_
      have := (mem_filter.1 (hT'H ht)).2
      refine disjoint_left.2 fun x hx hx' => ?_
      rw [mem_Ico] at hx hx'
      omega
    · intro h hh
      by_cases hc : H.min' hne + L (H.min' hne) ≤ h
      · obtain ⟨t, ht, hht⟩ := hT'c h (mem_filter.2 ⟨hh, hc⟩)
        exact ⟨t, mem_insert_of_mem ht, hht⟩
      · refine ⟨H.min' hne, mem_insert_self _ _, ?_⟩
        rw [mem_Ico]
        exact ⟨H.min'_le h hh, by omega⟩

/-- Iterating the log-Lipschitz condition: `f t ≤ 2^{η s} f (t + s)`. -/
private lemma le_rpow_mul_of_isLogLipschitz {η : ℝ} {f : ℤ → ℝ} (hf : IsLogLipschitz η f)
    (t : ℤ) (s : ℕ) : f t ≤ (2 : ℝ) ^ (η * s) * f (t + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    calc f t ≤ (2 : ℝ) ^ (η * s) * f (t + s) := ih
      _ ≤ (2 : ℝ) ^ (η * s) * ((2 : ℝ) ^ η * f (t + s + 1)) := by
          gcongr
          exact (hf (t + s)).2
      _ = (2 : ℝ) ^ (η * ↑(s + 1)) * f (t + ↑(s + 1)) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos]
          congr 2 <;> push_cast <;> ring

open Classical in
/-- The interval `[t, t + L)` starting at a high point `t` (where `g t ≥ 2^{μ²} a`) in the proof
of Proposition 4.7, with properties (b)-(d) of the paper: `L ≥ μ⁻²`, `L ≤ N`, and the number of
points with `g ≤ a` lies between `4 μ L` and `8 μ L`. It is chosen just before the first prefix
with more than `8 μ` times its length such points. -/
private lemma exists_interval_length {g : ℤ → ℝ} {R μ a : ℝ} {N : ℕ} {a₀ t : ℤ}
    (hR : 0 < R) (hμ₀ : 0 < μ) (hμ : μ ≤ 1 / 64) (hg : ∀ t, 0 ≤ g t)
    (hlip : IsLogLipschitz (μ ^ 4) g) (hsum : ∀ b : ℤ, ∑ u ∈ Ico b (b + N), g u ≤ R * N)
    (ha : 4 * R ≤ a) (ht : t ∈ Ico a₀ (a₀ + N)) (hta : (2 : ℝ) ^ (μ ^ 2) * a ≤ g t) :
    ∃ L : ℕ, 1 / μ ^ 2 ≤ L ∧ L ≤ N ∧ (#{u ∈ Ico t (t + L) | g u ≤ a} : ℝ) ≤ 8 * μ * L ∧
      4 * μ * L ≤ #{u ∈ Ico t (t + L) | g u ≤ a} := by
  have ha0 : 0 < a := by linarith
  rw [mem_Ico] at ht
  have hFN : 8 * μ * ((N + 1 : ℕ) : ℝ) <
      (#{u ∈ Ico t (t + ((N + 1 : ℕ) : ℤ)) | g u ≤ a} : ℝ) := by
    by_contra hcon
    replace hcon := not_lt.1 hcon
    set X := Ico t (t + ((N + 1 : ℕ) : ℤ)) with hXdef
    have hXcard : #X = N + 1 := by simp [X]
    have hsplit := card_filter_add_card_filter_not (s := X) (fun u => g u ≤ a)
    have hlow : a * #{u ∈ X | ¬ g u ≤ a} ≤ ∑ u ∈ X, g u := by
      calc a * #{u ∈ X | ¬ g u ≤ a} = ∑ u ∈ X with ¬ g u ≤ a, a := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ X with ¬ g u ≤ a, g u :=
            sum_le_sum fun u hu => (not_le.1 (mem_filter.1 hu).2).le
        _ ≤ ∑ u ∈ X, g u :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => hg u)
    have hup : ∑ u ∈ X, g u ≤ 2 * R * N := by
      have hXsub : X ⊆ Ico a₀ (a₀ + N) ∪ Ico (a₀ + N) (a₀ + N + N) := by
        intro u hu
        simp only [X, mem_Ico, mem_union] at hu ⊢
        push_cast at hu
        omega
      calc ∑ u ∈ X, g u ≤ ∑ u ∈ Ico a₀ (a₀ + N) ∪ Ico (a₀ + N) (a₀ + N + N), g u :=
            sum_le_sum_of_subset_of_nonneg hXsub (fun u _ _ => hg u)
        _ = ∑ u ∈ Ico a₀ (a₀ + N), g u + ∑ u ∈ Ico (a₀ + N) (a₀ + N + N), g u :=
            sum_union (Ico_disjoint_Ico_consecutive _ _ _)
        _ ≤ R * N + R * N := add_le_add (hsum a₀) (hsum (a₀ + N))
        _ = 2 * R * N := by ring
    have hcnt : ((N + 1 : ℕ) : ℝ) = #{u ∈ X | g u ≤ a} + #{u ∈ X | ¬ g u ≤ a} := by
      rw [← hXcard]
      exact_mod_cast hsplit.symm
    have hhigh : (7 / 8 : ℝ) * (N + 1) ≤ #{u ∈ X | ¬ g u ≤ a} := by
      push_cast at hcnt hcon
      nlinarith
    have h1 : 4 * R * ((7 / 8 : ℝ) * (N + 1)) ≤ a * #{u ∈ X | ¬ g u ≤ a} := by
      gcongr
    nlinarith
  have hF : ∃ n : ℕ, 8 * μ * (n : ℝ) < (#{u ∈ Ico t (t + (n : ℤ)) | g u ≤ a} : ℝ) :=
    ⟨N + 1, hFN⟩
  have hn₀ := Nat.find_spec hF
  have hn₀N : Nat.find hF ≤ N + 1 := Nat.find_min' hF hFN
  have hn₀pos : Nat.find hF ≠ 0 := by
    intro h
    rw [h] at hn₀
    simp at hn₀
  obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero hn₀pos
  have hnotL := Nat.find_min hF (m := L) (by omega)
  rw [hL] at hn₀
  -- a low point among the first `L + 1`
  obtain ⟨u, hu⟩ : {u ∈ Ico t (t + ((L.succ : ℕ) : ℤ)) | g u ≤ a}.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #{u ∈ Ico t (t + ((L.succ : ℕ) : ℤ)) | g u ≤ a} :=
      lt_of_le_of_lt (by positivity) hn₀
    exact_mod_cast this
  rw [mem_filter, mem_Ico] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
  obtain ⟨s, rfl⟩ := Int.le.dest hu1
  have hsL : (s : ℝ) ≤ L := by
    have : s ≤ L := by push_cast at hu2; omega
    exact_mod_cast this
  have hs : 1 / μ ^ 2 ≤ s := by
    have h2 : (2 : ℝ) ^ (μ ^ 2) * a ≤ (2 : ℝ) ^ (μ ^ 4 * s) * a :=
      calc (2 : ℝ) ^ (μ ^ 2) * a ≤ g t := hta
        _ ≤ (2 : ℝ) ^ (μ ^ 4 * s) * g (t + s) := le_rpow_mul_of_isLogLipschitz hlip t s
        _ ≤ (2 : ℝ) ^ (μ ^ 4 * s) * a := by gcongr
    have h3 : (2 : ℝ) ^ (μ ^ 2) ≤ (2 : ℝ) ^ (μ ^ 4 * s) := le_of_mul_le_mul_right h2 ha0
    have h4 : μ ^ 2 ≤ μ ^ 4 * s := (Real.rpow_le_rpow_left_iff one_lt_two).1 h3
    rw [div_le_iff₀ (by positivity)]
    have h5 : μ ^ 2 * 1 ≤ μ ^ 2 * (s * μ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hL1 : 1 / μ ^ 2 ≤ L := hs.trans hsL
  have h64 : 64 ≤ 1 / μ := by
    rw [le_div_iff₀ hμ₀]
    linarith
  have hμL : 1 ≤ 4 * μ * L := by
    have h1 : μ * (1 / μ ^ 2) ≤ μ * L := mul_le_mul_of_nonneg_left hL1 hμ₀.le
    have h2 : μ * (1 / μ ^ 2) = 1 / μ := by field_simp
    nlinarith
  have hstep : #{u ∈ Ico t (t + ((L.succ : ℕ) : ℤ)) | g u ≤ a} ≤
      #{u ∈ Ico t (t + (L : ℤ)) | g u ≤ a} + 1 := by
    calc _ ≤ #(insert (t + L) {u ∈ Ico t (t + (L : ℤ)) | g u ≤ a}) := by
          refine card_le_card fun v hv => ?_
          simp only [mem_filter, mem_Ico, mem_insert] at hv ⊢
          push_cast at hv
          by_cases hvL : v = t + L
          · exact Or.inl hvL
          · exact Or.inr ⟨⟨hv.1.1, by omega⟩, hv.2⟩
      _ ≤ _ := card_insert_le _ _
  have hstep' : (#{u ∈ Ico t (t + ((L.succ : ℕ) : ℤ)) | g u ≤ a} : ℝ) ≤
      #{u ∈ Ico t (t + (L : ℤ)) | g u ≤ a} + 1 := by exact_mod_cast hstep
  have hup := not_lt.1 hnotL
  refine ⟨L, hL1, by omega, hup, ?_⟩
  have hc : ((L.succ : ℕ) : ℝ) = (L : ℝ) + 1 := Nat.cast_succ L
  nlinarith


open Classical in
/-- **Proposition 4.7 of the paper** (the `ℓ₂` update). There are universal constants `C, c > 0`
such that the following holds. Let `R > 0`, `0 < p < 1`, `0 < μ ≤ 1/64`, `1 ≤ N ≤ l` and
`j ∈ ℤ`; let `g₁, g₂ ≥ 0` be summable, let `log₂ g₁` be `μ⁴`-Lipschitz, let every `N`
consecutive values of `g₁` sum to at most `R N`, and let some `N` consecutive values of `g₁`
include at least `μ N` values `≥ 8R`. Then for at least `(1 - C μ) l` of the shifts
`y ∈ [j, j + l)`, the function `(1 - p) g₁ + p g₂ (· + y)` has squared `ℓ₂`-norm at most
`(1 - p) ‖g₁‖₂² + p ‖g₂‖₂² - c p (1 - p) μ⁶ R² N`. -/
theorem card_l2_update_ge :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (R p μ : ℝ) (N : ℕ) (g₁ g₂ : ℤ → ℝ) (j : ℤ) (l : ℕ),
      0 < R → 0 < p → p < 1 → 0 < μ → μ ≤ 1 / 64 → 1 ≤ N → N ≤ l →
      (∀ t, 0 ≤ g₁ t) → Summable g₁ → (∀ t, 0 ≤ g₂ t) → Summable g₂ →
      IsLogLipschitz (μ ^ 4) g₁ →
      (∀ a : ℤ, ∑ t ∈ Ico a (a + N), g₁ t ≤ R * N) →
      (∃ a₀ : ℤ, μ * N ≤ #{t ∈ Ico a₀ (a₀ + N) | 8 * R ≤ g₁ t}) →
      (1 - C * μ) * l ≤ #{y ∈ Ico j (j + l) |
        ∑' t, ((1 - p) * g₁ t + p * g₂ (t + y)) ^ 2 ≤
          (1 - p) * ∑' t, g₁ t ^ 2 + p * ∑' t, g₂ t ^ 2 - c * p * (1 - p) * μ ^ 6 * R ^ 2 * N} := by
  refine ⟨1024, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro R p μ N g₁ g₂ j l hR hp₀ hp₁ hμ₀ hμ hN hNl hg₁ hs₁ hg₂ hs₂ hlip hsum ⟨a₀, ha₀⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  -- The level `a`: few points of `Ĩ = [a₀, a₀ + 2N)` have values in `(a, 2^{μ²} a]`.
  obtain ⟨a, ha4, ha8, hmid⟩ :=
    exists_sparse_level hR hμ₀ hμ g₁ (Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ)))
  set r : ℝ := (2 : ℝ) ^ (μ ^ 2) with hr
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two (by positivity)
  have hrμ : μ ^ 2 / 2 ≤ r - 1 := by
    have := Real.add_one_le_exp (Real.log 2 * μ ^ 2)
    rw [hr, Real.rpow_def_of_pos two_pos]
    have h2 := mul_le_mul_of_nonneg_right
      (le_of_lt (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2)) (sq_nonneg μ)
    linarith
  have hS : (#(Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ))) : ℝ) = 2 * N := by
    rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    push_cast
    ring
  rw [hS] at hmid
  have ha0 : 0 < a := by linarith
  have hμ2 : 1 ≤ 1 / μ ^ 2 := by
    have := pow_le_pow_left₀ hμ₀.le hμ 2
    rw [le_div_iff₀ (by positivity), one_mul]
    norm_num at this
    linarith
  -- The high points of `I₀ = [a₀, a₀ + N)`.
  have hHcard : μ * N ≤ #{t ∈ Ico a₀ (a₀ + N) | r * a ≤ g₁ t} := by
    refine ha₀.trans ?_
    exact_mod_cast card_le_card (monotone_filter_right _ fun t _ ht => ha8.trans ht)
  -- The interval starting at each high point.
  have hex : ∀ t, ∃ L : ℕ, t ∈ {t ∈ Ico a₀ (a₀ + N) | r * a ≤ g₁ t} →
      (1 / μ ^ 2 ≤ L ∧ L ≤ N ∧ (#{u ∈ Ico t (t + L) | g₁ u ≤ a} : ℝ) ≤ 8 * μ * L ∧
        4 * μ * L ≤ #{u ∈ Ico t (t + L) | g₁ u ≤ a}) := by
    intro t
    by_cases ht : t ∈ {t ∈ Ico a₀ (a₀ + N) | r * a ≤ g₁ t}
    · obtain ⟨L, hL⟩ := exists_interval_length hR hμ₀ hμ hg₁ hlip hsum ha4
        (mem_filter.1 ht).1 (mem_filter.1 ht).2
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose L hL using hex
  obtain ⟨T, hTH, hTd, hTc⟩ := exists_disjoint_cover L {t ∈ Ico a₀ (a₀ + N) | r * a ≤ g₁ t}
    (fun t ht => by
      have : (1 : ℝ) ≤ L t := hμ2.trans (hL t ht).1
      exact_mod_cast this)
  have hTL := fun t (ht : t ∈ T) => hL t (hTH ht)
  have hsubI : ∀ t ∈ T, Ico t (t + L t) ⊆ Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ)) := by
    intro t ht u hu
    have h1 := (mem_filter.1 (hTH ht)).1
    have h2 : L t ≤ N := (hTL t ht).2.1
    rw [mem_Ico] at h1 hu ⊢
    push_cast
    omega
  -- The intervals cover the high points, so their total length is at least `μ N`.
  have hST : μ * N ≤ ∑ t ∈ T, (L t : ℝ) := by
    have h1 : {t ∈ Ico a₀ (a₀ + N) | r * a ≤ g₁ t} ⊆ T.biUnion (fun t => Ico t (t + L t)) :=
      fun h hh => by
        obtain ⟨t, ht, hht⟩ := hTc h hh
        exact mem_biUnion.2 ⟨t, ht, hht⟩
    have h3 := card_le_card h1
    rw [card_biUnion hTd] at h3
    calc μ * N ≤ #{t ∈ Ico a₀ (a₀ + N) | r * a ≤ g₁ t} := hHcard
      _ ≤ ((∑ t ∈ T, #(Ico t (t + L t)) : ℕ) : ℝ) := by exact_mod_cast h3
      _ = ∑ t ∈ T, (L t : ℝ) := by push_cast; exact sum_congr rfl fun t _ => by simp
  -- Intervals with few middle values are good; the bad ones have total length `≤ μ N / 2`.
  have hbad : ∑ t ∈ T with ¬ ((#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤
      8 * μ * L t), (L t : ℝ) ≤ μ * N / 2 := by
    have hd : ((T.filter fun t => ¬ ((#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤
        8 * μ * L t) : Finset ℤ) : Set ℤ).PairwiseDisjoint
          (fun t => {u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a}) :=
      (hTd.subset (coe_subset.2 (filter_subset _ _))).mono (fun t => filter_subset _ _)
    have hsub : (T.filter fun t => ¬ ((#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤
        8 * μ * L t)).biUnion (fun t => {u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a}) ⊆
          {t ∈ Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ)) | a < g₁ t ∧ g₁ t ≤ r * a} := by
      intro u hu
      obtain ⟨t, ht, hu⟩ := mem_biUnion.1 hu
      obtain ⟨hu1, hu2, hu3⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨hsubI t (mem_filter.1 ht).1 hu1, hu2, hu3.le⟩
    have h3 := card_le_card hsub
    rw [card_biUnion hd] at h3
    have h4 : 8 * μ * ∑ t ∈ T with ¬ ((#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤
        8 * μ * L t), (L t : ℝ) ≤ 8 * μ * (μ * N / 2) := by
      calc _ = ∑ t ∈ T with ¬ ((#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤
            8 * μ * L t), 8 * μ * (L t : ℝ) := by rw [mul_sum]
        _ ≤ ∑ t ∈ T with ¬ ((#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤
            8 * μ * L t), (#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) :=
            sum_le_sum fun t ht => (not_le.1 (mem_filter.1 ht).2).le
        _ ≤ (#{t ∈ Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ)) | a < g₁ t ∧ g₁ t ≤ r * a} : ℝ) := by
            exact_mod_cast h3
        _ ≤ 2 * μ ^ 2 * (2 * N) := hmid
        _ = 8 * μ * (μ * N / 2) := by ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hSG : μ * N / 2 ≤ ∑ t ∈ T with (#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤
      8 * μ * L t, (L t : ℝ) := by
    have := sum_filter_add_sum_filter_not T
      (fun t => (#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤ 8 * μ * L t)
      (fun t => (L t : ℝ))
    linarith
  -- Lemma 4.9 on each good interval.
  have hκpos : 0 < (r - 1) * (4 * R) := mul_pos (by linarith) (by positivity)
  have h49 : ∀ t ∈ T, (#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤ 8 * μ * L t →
      (#{y ∈ Ico j (j + l) | (#{u ∈ Ico t (t + L t) |
        (r - 1) * (4 * R) / 2 ≤ |g₁ u - g₂ (u + y)|} : ℝ) < 8 * μ * L t / 4} : ℝ) ≤
          64 * (8 * μ) * l := by
    intro t ht htQ
    obtain ⟨-, hLN, hlow1, hlow2⟩ := hTL t ht
    refine card_shift_close_le (by positivity) t (L t)
      {u ∈ Ico t (t + L t) | r * a ≤ g₁ u} {u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a}
      {u ∈ Ico t (t + L t) | g₁ u ≤ a} ?_ ⟨by linarith, hlow1⟩ htQ ?_ j l (hLN.trans hNl)
    · ext u
      simp only [mem_union, mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hu
        rcases le_or_gt (g₁ u) a with h | h
        · exact Or.inr ⟨hu, h⟩
        · rcases le_or_gt (r * a) (g₁ u) with h' | h'
          · exact Or.inl (Or.inl ⟨hu, h'⟩)
          · exact Or.inl (Or.inr ⟨hu, h, h'⟩)
    · intro t₁ ht₁ t₃ ht₃
      have h1 := (mem_filter.1 ht₁).2
      have h3 := (mem_filter.1 ht₃).2
      have : (r - 1) * (4 * R) ≤ (r - 1) * a := mul_le_mul_of_nonneg_left ha4 (by linarith)
      linarith
  -- Markov's inequality over the shifts `y`.
  set G := T.filter (fun t => (#{u ∈ Ico t (t + L t) | a < g₁ u ∧ g₁ u < r * a} : ℝ) ≤
    8 * μ * L t) with hG
  have hGT : G ⊆ T := filter_subset _ _
  set κ := (r - 1) * (4 * R) with hκ
  obtain ⟨w, hw⟩ : ∃ w : ℤ → ℤ → ℝ,
      w = fun t y => (#{u ∈ Ico t (t + L t) | κ / 2 ≤ |g₁ u - g₂ (u + y)|} : ℝ) := ⟨_, rfl⟩
  have hwe : ∀ t y, w t y = (#{u ∈ Ico t (t + L t) | κ / 2 ≤ |g₁ u - g₂ (u + y)|} : ℝ) := by
    subst hw; intro t y; rfl
  have h49' : ∀ t ∈ G, (#{y ∈ Ico j (j + l) | w t y < 8 * μ * L t / 4} : ℝ) ≤
      64 * (8 * μ) * l := by
    subst hw
    exact fun t ht => h49 t (hGT ht) (mem_filter.1 ht).2
  obtain ⟨Bad, hBad⟩ : ∃ B : Finset ℤ, B = {y ∈ Ico j (j + l) |
      ∑ t ∈ G with ¬ (w t y < 8 * μ * L t / 4), (L t : ℝ) < μ * N / 4} := ⟨_, rfl⟩
  have hSGpos : 0 < ∑ t ∈ G, (L t : ℝ) := lt_of_lt_of_le (by positivity) hSG
  have hBadcard : (#Bad : ℝ) ≤ 1024 * μ * l := by
    have hwB : ∀ y ∈ Bad, (∑ t ∈ G, (L t : ℝ)) / 2 ≤
        ∑ t ∈ G with w t y < 8 * μ * L t / 4, (L t : ℝ) := by
      intro y hy
      rw [hBad] at hy
      have h1 := sum_filter_add_sum_filter_not G (fun t => w t y < 8 * μ * L t / 4)
        (fun t => (L t : ℝ))
      have h2 := (mem_filter.1 hy).2
      linarith
    have hdouble : ∑ y ∈ Ico j (j + l), ∑ t ∈ G with w t y < 8 * μ * L t / 4, (L t : ℝ) =
        ∑ t ∈ G, (L t : ℝ) * #{y ∈ Ico j (j + l) | w t y < 8 * μ * L t / 4} := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hA : (#Bad : ℝ) * ((∑ t ∈ G, (L t : ℝ)) / 2) ≤
        ∑ y ∈ Bad, ∑ t ∈ G with w t y < 8 * μ * L t / 4, (L t : ℝ) := by
      simpa using card_nsmul_le_sum Bad _ _ hwB
    have hB : ∑ y ∈ Bad, ∑ t ∈ G with w t y < 8 * μ * L t / 4, (L t : ℝ) ≤
        ∑ y ∈ Ico j (j + l), ∑ t ∈ G with w t y < 8 * μ * L t / 4, (L t : ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg ?_
        (fun y _ _ => sum_nonneg fun t _ => Nat.cast_nonneg _)
      rw [hBad]
      exact filter_subset _ _
    have hC : ∑ t ∈ G, (L t : ℝ) * #{y ∈ Ico j (j + l) | w t y < 8 * μ * L t / 4} ≤
        ∑ t ∈ G, (L t : ℝ) * (64 * (8 * μ) * l) :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h49' t ht) (Nat.cast_nonneg _)
    rw [← sum_mul] at hC
    have : (#Bad : ℝ) * ((∑ t ∈ G, (L t : ℝ)) / 2) ≤
        (1024 * μ * l) * ((∑ t ∈ G, (L t : ℝ)) / 2) := by
      linarith
    exact le_of_mul_le_mul_right this (by positivity)
  -- Every good shift decreases the `ℓ₂`-norm (Lemma 4.8).
  have hsq₁ : Summable fun t => g₁ t ^ 2 := summable_sq_of_nonneg hg₁ hs₁
  have hsq₂ : Summable fun t => g₂ t ^ 2 := summable_sq_of_nonneg hg₂ hs₂
  have hgood : ∀ y ∈ Ico j (j + l), y ∉ Bad →
      ∑' t, ((1 - p) * g₁ t + p * g₂ (t + y)) ^ 2 ≤
        (1 - p) * ∑' t, g₁ t ^ 2 + p * ∑' t, g₂ t ^ 2 -
          1 / 2 * p * (1 - p) * μ ^ 6 * R ^ 2 * N := by
    intro y hy hyB
    have hge : μ * N / 4 ≤ ∑ t ∈ G with ¬ (w t y < 8 * μ * L t / 4), (L t : ℝ) := by
      by_contra h
      exact hyB (hBad ▸ mem_filter.2 ⟨hy, not_le.1 h⟩)
    have hd : ((G.filter fun t => ¬ (w t y < 8 * μ * L t / 4) : Finset ℤ) : Set ℤ).PairwiseDisjoint
        (fun t => {u ∈ Ico t (t + L t) | κ / 2 ≤ |g₁ u - g₂ (u + y)|}) :=
      (hTd.subset (coe_subset.2 ((filter_subset _ _).trans hGT))).mono
        (fun t => filter_subset _ _)
    obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, s = (G.filter fun t => ¬ (w t y < 8 * μ * L t / 4)).biUnion
        (fun t => {u ∈ Ico t (t + L t) | κ / 2 ≤ |g₁ u - g₂ (u + y)|}) := ⟨_, rfl⟩
    have hscard : μ ^ 2 * N / 2 ≤ (#s : ℝ) := by
      rw [hs, card_biUnion hd]
      push_cast
      calc μ ^ 2 * N / 2 ≤ 2 * μ * ∑ t ∈ G with ¬ (w t y < 8 * μ * L t / 4), (L t : ℝ) := by
            have := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 * μ)
            linarith
        _ = ∑ t ∈ G with ¬ (w t y < 8 * μ * L t / 4), 2 * μ * (L t : ℝ) := by rw [mul_sum]
        _ ≤ ∑ t ∈ G with ¬ (w t y < 8 * μ * L t / 4),
            (#{u ∈ Ico t (t + L t) | κ / 2 ≤ |g₁ u - g₂ (u + y)|} : ℝ) :=
            sum_le_sum fun t ht => by
              have := not_lt.1 (mem_filter.1 ht).2
              rw [hwe] at this
              linarith
    have hsmem : ∀ u ∈ s, κ / 2 ≤ |g₁ u - g₂ (u + y)| := by
      intro u hu
      rw [hs] at hu
      obtain ⟨t, -, hu⟩ := mem_biUnion.1 hu
      exact (mem_filter.1 hu).2
    have hsq₂y : Summable fun u => g₂ (u + y) ^ 2 := (Equiv.addRight y).summable_iff.2 hsq₂
    have h48 := tsum_sq_convex_le (f := g₁) (g := fun u => g₂ (u + y)) hsq₁ hsq₂y
      (p := 1 - p) (κ := κ / 2) (by linarith) (by linarith) (by positivity) ⟨s, le_rfl, hsmem⟩
    beta_reduce at h48
    rw [sub_sub_cancel] at h48
    have hshift : ∑' u, g₂ (u + y) ^ 2 = ∑' u, g₂ u ^ 2 :=
      (Equiv.addRight y).tsum_eq (fun u => g₂ u ^ 2)
    rw [hshift] at h48
    refine h48.trans ?_
    have hκ2 : μ ^ 2 * R ≤ κ / 2 := by
      have := mul_le_mul_of_nonneg_right hrμ (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [hκ]
      linarith
    have hκ2' : μ ^ 4 * R ^ 2 ≤ (κ / 2) ^ 2 := by
      calc μ ^ 4 * R ^ 2 = (μ ^ 2 * R) ^ 2 := by ring
        _ ≤ (κ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hκ2 2
    have hpq : 0 ≤ (1 - p) * p := mul_nonneg (by linarith) hp₀.le
    have : 1 / 2 * p * (1 - p) * μ ^ 6 * R ^ 2 * N ≤ (1 - p) * p * (κ / 2) ^ 2 * #s := by
      calc 1 / 2 * p * (1 - p) * μ ^ 6 * R ^ 2 * N
          = (1 - p) * p * (μ ^ 4 * R ^ 2) * (μ ^ 2 * N / 2) := by ring
        _ ≤ (1 - p) * p * (κ / 2) ^ 2 * #s := by gcongr
    linarith
  -- Count the good shifts.
  refine le_trans ?_ (Nat.cast_le.2 (card_le_card (s := Ico j (j + l) \ Bad) ?_))
  · have h1 := card_le_card_sdiff_add_card (s := Ico j (j + (l : ℤ))) (t := Bad)
    have h2 : #(Ico j (j + (l : ℤ))) = l := by simp
    rw [h2] at h1
    have h3 : (l : ℝ) ≤ #(Ico j (j + (l : ℤ)) \ Bad) + #Bad := by exact_mod_cast h1
    linarith
  · intro y hy
    rw [mem_sdiff] at hy
    exact mem_filter.2 ⟨hy.1, hgood y hy.1 hy.2⟩

end MathlibExt.Probability.RandomBernoulliMatrices
