/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import MathlibExt.Probability.IIDRepeatProbability
import MathlibExt.InformationTheory.MutualInformation

/-!
# Entropy accounting for threshold source compression

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3.2, (16.5)–(16.6), pp. 315–316, and §16.4.1, Proposition
16.4.4, p. 321.
-/

public section

namespace InformationTheory.PolarCompression

open Finset Real

private abbrev Word (n : ℕ) := Fin n → Bool

/-- **Prefix-conditioned bit entropy.** For a law $W$ on $n$ bits and a position $i<n$,
measure the Shannon entropy of $W_i$ in bits given the tuple at positions $0,\ldots,i-1$.
At position zero that tuple is empty.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3, equations (16.5)–(16.6), pp. 315–316. -/
@[expose] noncomputable def prefixBitEntropy {n : ℕ} (W : PMF (Fin n → Bool))
    (i : Fin n) : ℝ :=
  finiteConditionalEntropy (W.map (fun w ↦ ((fun j : Fin i.val ↦ w ⟨j.val, j.isLt.trans i.isLt⟩),
    w i)))

private lemma entropy_nil (W : PMF (Word 0)) : shannonEntropy W = 0 := by
  apply le_antisymm _ (shannonEntropy_nonneg _)
  simpa using shannonEntropy_le_logb_card W

/-- **Entropy chain rule for a bit word.** For any joint PMF on $n$ binary coordinates, summing
all the prefix-conditioned bit entropies gives the entropy of the entire word, in bits.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3, equations (16.5)–(16.6), pp. 315–316. -/
theorem sum_prefixBitEntropy {n : ℕ} (W : PMF (Fin n → Bool)) :
    ∑ i, prefixBitEntropy W i = shannonEntropy W := by
  induction n with
  | zero => simp [entropy_nil]
  | succ n ih =>
    let e := (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm.trans (Equiv.prodComm _ _)
    have last := shannonEntropy_eq_add_finiteConditionalEntropy (W.map e)
    rw [shannonEntropy_map_equiv, PMF.map_comp] at last
    have step (i : Fin n) : prefixBitEntropy W i.castSucc =
        prefixBitEntropy (W.map (fun w ↦ Fin.init w)) i := by
      simp only [prefixBitEntropy, PMF.map_comp]; rfl
    rw [Fin.sum_univ_castSucc, sum_congr rfl (fun i _ ↦ step i), ih]
    exact last.symm

private lemma iid_entropy (p : PMF Bool) (n : ℕ) : shannonEntropy (p.iidTuple n) =
    n * shannonEntropy p := by
  induction n with
  | zero => simp [entropy_nil]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
    let P := prodJoint p (p.iidTuple n)
    have split : (p.iidTuple (n + 1)).map e.symm = P := by
      classical
      apply PMF.ext
      rintro ⟨a, w⟩
      rw [PMF.map_apply, tsum_eq_single (e (a, w))]
      · simp only [Equiv.symm_apply_apply, ite_true, PMF.iidTuple_apply, Fin.prod_univ_succ]
        change _ = prodJoint p (p.iidTuple n) (a, w)
        rw [prodJoint_apply, PMF.iidTuple_apply]
        simp [e, Fin.consEquiv]
      · intro x hx
        apply ite_eq_right
        exact fun h ↦ hx (e.symm.injective (h.symm.trans (e.symm_apply_apply _).symm))
    have hm₁ := (p.iidTuple n).tsum_coe
    have hm₂ := p.tsum_coe
    rw [tsum_fintype] at hm₁ hm₂
    have fst : P.map Prod.fst = p := by
      ext x
      rw [PMF.map_fst_apply]
      simp only [P, prodJoint_apply, ← mul_sum, hm₁, mul_one]
    have snd : P.map Prod.snd = p.iidTuple n := by
      ext x
      rw [PMF.map_snd_apply]
      simp only [P, prodJoint_apply, ← sum_mul, hm₂, one_mul]
    have hmi := mutualInfo_prodJoint p (p.iidTuple n)
    change finiteMutualInformation P * log 2 = 0 at hmi
    have hz := (mul_eq_zero.mp hmi).resolve_right (log_pos one_lt_two).ne'
    rw [finiteMutualInformation_eq, fst, snd, ih] at hz
    rw [← shannonEntropy_map_equiv (p.iidTuple (n + 1)) e.symm, split, Nat.cast_succ]
    linarith

/-- **Entropy budget under invertible encoding.** Suppose an $n$-tuple has independent bits
of common law $p$, and $T$ bijects binary words of that length. For $W=T(Z)$ the sum of its
prefix-conditioned entropies is $n h_2(p(1))$. Endpoint biases are allowed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3, equation (16.5), p. 315. -/
theorem sum_prefixBitEntropy_iid (p : PMF Bool) (n : ℕ) (T : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ∑ i, prefixBitEntropy ((p.iidTuple n).map T) i = n * (binEntropy (p true).toReal / log 2) := by
  rw [sum_prefixBitEntropy, shannonEntropy_map_equiv, iid_entropy,
    shannonEntropy_eq_binEntropy_div_log_two]

/-- **Stored coordinates.** For a law $W$ on $n$ bits and real threshold $\tau$, keep the
positions $i$ satisfying $H(W_i\mid W_{<i})\ge\tau$, including ties.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3, equations (16.5)–(16.6), pp. 315–316. -/
@[expose] noncomputable def storedCoordinates {n : ℕ} (W : PMF (Fin n → Bool)) (τ : ℝ) :=
  univ.filter (fun i ↦ τ ≤ prefixBitEntropy W i)

/-- **Threshold source compressor.** Given a binary source law $P$, a bijection $T$ of the
$n$-bit words and a threshold $\tau$, output the bits of $T(z)$ indexed by the stored set for
$T_*P$. Thus the output length is the cardinality of that set, independently of $z$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.3 and Proposition 16.4.4, p. 321
(fixed-length output). -/
@[expose] noncomputable def compress {n : ℕ} (P : PMF (Fin n → Bool))
    (T : (Fin n → Bool) ≃ (Fin n → Bool))
    (τ : ℝ) (z : Fin n → Bool) : storedCoordinates (P.map T) τ → Bool := fun i ↦ T z i.val

private lemma bit_bounds {n : ℕ} (W : PMF (Word n)) (i : Fin n) :
    prefixBitEntropy W i ∈ Set.Icc 0 1 := by
  refine ⟨finiteConditionalEntropy_nonneg _, (finiteConditionalEntropy_le _).trans ?_⟩
  exact (shannonEntropy_le_logb_card _).trans_eq (by simp)

/-- **Entropy omitted below threshold.** Let $W$ be any law on $n$ binary positions. With
threshold $\tau$ and stored set $S$, the total entropy is at most the sum of the stored
conditional entropies plus $(n-|S|)\tau$. Here the subtraction is in $\mathbb R$; it is
nonnegative because $S$ is a set of positions.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3, equation (16.6), p. 316. -/
theorem entropy_le_stored_sum_add {n : ℕ} (W : PMF (Fin n → Bool)) (τ : ℝ) :
    shannonEntropy W ≤ (∑ i ∈ storedCoordinates W τ, prefixBitEntropy W i) +
      (n - ((storedCoordinates W τ).card : ℝ)) * τ := by
  classical
  let S := storedCoordinates W τ
  have hout (i : Fin n) (hi : i ∈ Sᶜ) : prefixBitEntropy W i ≤ τ := by
    have h := mem_compl.mp hi
    exact (lt_of_not_ge (fun hτ ↦ h (mem_filter.mpr ⟨mem_univ _, hτ⟩))).le
  have hcard : (Sᶜ.card : ℝ) = n - (S.card : ℝ) := by
    rw [card_compl, Nat.cast_sub S.card_le_univ, Fintype.card_fin]
  rw [← sum_prefixBitEntropy W, ← sum_add_sum_compl S]
  apply add_le_add le_rfl
  calc _ ≤ ∑ _i ∈ Sᶜ, τ := sum_le_sum hout
       _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]

private lemma count_bounds {n : ℕ} (h : Fin n → ℝ) (hh : ∀ i, h i ∈ Set.Icc 0 1) {τ : ℝ}
    (hτ : 0 ≤ τ) (hlt : τ < 1) :
    let S := univ.filter (fun i ↦ τ ≤ h i)
    let M := univ.filter (fun i ↦ τ ≤ h i ∧ h i ≤ 1 - τ)
    (∑ i, h i) ≤ n * τ + (1 - τ) * (S.card : ℝ) ∧
      (1 - τ) * (S.card : ℝ) ≤ (1 - τ) * (M.card : ℝ) + ∑ i, h i := by
  intro S M
  let b (i : Fin n) : ℝ := if τ ≤ h i then 1 else 0
  let m (i : Fin n) : ℝ := if τ ≤ h i ∧ h i ≤ 1 - τ then 1 else 0
  have h₁ (i) : h i ≤ τ + (1 - τ) * b i := by
    by_cases hi : τ ≤ h i
    · simpa [b, hi] using (hh i).2
    · simpa [b, hi] using (le_of_lt (lt_of_not_ge hi))
  have h₂ (i) : (1 - τ) * b i ≤ (1 - τ) * m i + h i := by
    by_cases hi : τ ≤ h i <;> by_cases hj : h i ≤ 1 - τ <;>
      simp [b, m, hi, hj] <;> linarith [(hh i).1]
  have B : ∑ i, b i = (S.card : ℝ) := sum_boole _ _
  have C : ∑ i, m i = (M.card : ℝ) := sum_boole _ _
  have H := sum_le_sum (s := univ) fun i _ ↦ h₁ i
  have J := sum_le_sum (s := univ) fun i _ ↦ h₂ i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    B, C] at H J
  exact ⟨H, J⟩

/-- **Rate lower bound without polarization.** Sample $n>0$ independent bits of law $p$,
apply any word bijection $T$, and keep positions with prefix-conditioned entropy at least
$0\le\tau<1$. Even without any hypothesis about intermediate entropies, the stored fraction
is at least $(h_2(p(1))-\tau)/(1-\tau)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3, equations (16.5)–(16.8), pp. 315–316 (finite lower bound).
-/
theorem iid_threshold_rate_lower {n : ℕ} (hn : 0 < n) (p : PMF Bool)
    (T : (Fin n → Bool) ≃ (Fin n → Bool)) {τ : ℝ} (hτ : 0 ≤ τ) (hlt : τ < 1) :
    let W := (p.iidTuple n).map T
    (binEntropy (p true).toReal / log 2 - τ) / (1 - τ) ≤
      (storedCoordinates W τ).card / (n : ℝ) := by
  intro W
  have h := (count_bounds (prefixBitEntropy W) (bit_bounds W) hτ hlt).1
  rw [show ∑ i, prefixBitEntropy W i = n * (binEntropy (p true).toReal / log 2) from
    sum_prefixBitEntropy_iid p n T] at h
  change _ ≤ _ + (1 - τ) * ((storedCoordinates W τ).card : ℝ) at h
  rw [div_le_div_iff₀ (by linarith) (by exact_mod_cast hn)]
  nlinarith only [h]

/-- **Finite threshold rate bounds.** Let $n>0$ and let $T$ biject $n$-bit words sampled from
an iid Bernoulli source with one-bit entropy $H$. Keep transformed coordinates with conditional
entropy at least $0\le\tau<1$. If at most $\delta n$ coordinates fall in the closed middle
band $[\tau,1-\tau]$, the stored fraction lies between $(H-\tau)/(1-\tau)$ and
$\delta+H/(1-\tau)$. The lower estimate does not use the middle-band hypothesis.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3, equations (16.5)–(16.6), pp. 315–316, and §16.4,
Proposition 16.4.4, p. 321 (finite rate from an intermediate-band bound). -/
theorem iid_threshold_rate {n : ℕ} (hn : 0 < n) (p : PMF Bool)
    (T : (Fin n → Bool) ≃ (Fin n → Bool)) {τ δ : ℝ} (hτ : 0 ≤ τ) (hlt : τ < 1) :
    let W := (p.iidTuple n).map T
    let S := storedCoordinates W τ
    let H := binEntropy (p true).toReal / log 2
    (((univ.filter fun i ↦ τ ≤ prefixBitEntropy W i ∧ prefixBitEntropy W i ≤ 1 - τ).card : ℝ)
      ≤ δ * n) → (H - τ) / (1 - τ) ≤ S.card / (n : ℝ) ∧ S.card / (n : ℝ) ≤ δ + H / (1 - τ) := by
  intro W S H hm
  have hu := (count_bounds (prefixBitEntropy W) (bit_bounds W) hτ hlt).2
  have hsum : ∑ i, prefixBitEntropy W i = n * H := sum_prefixBitEntropy_iid p n T
  rw [hsum] at hu
  change (1 - τ) * (S.card : ℝ) ≤ _ at hu
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  have den : 0 < 1 - τ := by linarith
  refine ⟨iid_threshold_rate_lower hn p T hτ hlt, ?_⟩
  rw [div_le_iff₀ nn, add_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ den]
  nlinarith only [hu, mul_le_mul_of_nonneg_left hm den.le]

/-- **Rate within a prescribed slack.** Take $n>0$ iid binary symbols of law $p$ followed
by any invertible word transform. Suppose $0\le\tau\le1/2$ and the fraction in the closed
middle band is at most $\delta$. If $\delta+2\tau\le\varepsilon$, the threshold compressor
uses at most $h_2(p(1))+\varepsilon$ output bits per input bit.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Proposition 16.4.4, p. 321 (explicit finite sufficient
conditions; not a polarization theorem). -/
theorem iid_threshold_rate_le_entropy_add {n : ℕ} (hn : 0 < n) (p : PMF Bool)
    (T : (Fin n → Bool) ≃ (Fin n → Bool)) {τ δ ε : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ 1 / 2)
    (hslack : δ + 2 * τ ≤ ε) :
    let W := (p.iidTuple n).map T
    (((univ.filter fun i ↦ τ ≤ prefixBitEntropy W i ∧ prefixBitEntropy W i ≤ 1 - τ).card : ℝ)
      ≤ δ * n) → (storedCoordinates W τ).card / (n : ℝ) ≤
        binEntropy (p true).toReal / log 2 + ε := by
  intro W hm
  let H := binEntropy (p true).toReal / log 2
  have h := (iid_threshold_rate hn p T hτ (by linarith) hm).2
  have hH : H ≤ 1 := (div_le_one (log_pos one_lt_two)).mpr binEntropy_le_log_two
  have den : 0 < 1 - τ := by linarith
  change _ ≤ H + ε
  apply h.trans
  change δ + H / (1 - τ) ≤ H + ε
  suffices H / (1 - τ) ≤ H + 2 * τ by linarith
  rw [div_le_iff₀ den]
  nlinarith only [mul_le_mul_of_nonneg_right hH hτ, mul_nonneg hτ (by linarith : 0 ≤ 1 - 2 * τ)]

end InformationTheory.PolarCompression
