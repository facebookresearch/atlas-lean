/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Entropy gain from the XOR of independent bits

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5, Lemma 16.5.10(1)–(2), p. 331.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.BinaryXorEntropyGap

open Real Set

/-- **Binary convolution.** For independent bits with probabilities $p,q$ of being one,
$p\star q=p(1-q)+(1-p)q$ is the probability that their XOR is one.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5, Lemma 16.5.10(1)–(2), p. 331, for binary convolution. -/
def xorProb (p q : ℝ) : ℝ := p * (1 - q) + (1 - p) * q

/-- **Binary entropy in bits.** Divide the natural-log entropy by $\log 2$, so that a fair bit
has entropy one.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5, Lemma 16.5.10(1)–(2), p. 331, for the entropy convention in
bits. -/
noncomputable def entropyBits (p : ℝ) : ℝ := binEntropy p / log 2

private theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

private theorem compl_mem {q : ℝ} (hq : q ∈ Icc 0 1) : 1 - q ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩

/-- **XOR does not decrease entropy.** For independent Bernoulli bits, $H(p\star q)\ge H(q)$.
In particular this applies when $0\le p\le q\le 1/2$; the inequality does not need that ordering.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5, Lemma 16.5.10(1), p. 331, for ordered biases up to one half.
Here $p,q$ are the two success probabilities in $[0,1]$ and $H$ is binary entropy in bits. -/
theorem entropyBits_le_xor {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    entropyBits q ≤ entropyBits (xorProb p q) := by
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  have h := strictConcave_binEntropy.concaveOn.2 (compl_mem hq) hq hp.1 (sub_nonneg.mpr hp.2)
    (show p + (1 - p) = 1 by ring)
  simpa only [smul_eq_mul, binEntropy_one_sub, ← add_mul, add_sub_cancel, one_mul, xorProb] using h

private theorem strict_gain {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Icc 0 1) (hne : q ≠ 2⁻¹) :
    0 < entropyBits (xorProb p q) - entropyBits q := by
  apply sub_pos.mpr
  apply (div_lt_div_iff_of_pos_right log_two_pos).mpr
  have h := strictConcave_binEntropy.2 (compl_mem hq) hq (fun e ↦ hne (by linarith)) hp.1
    (sub_pos.mpr hp.2) (show p + (1 - p) = 1 by ring)
  simpa only [smul_eq_mul, binEntropy_one_sub, ← add_mul, add_sub_cancel, one_mul, xorProb] using h

/-- **Uniform positive entropy gain on a band.** Fix $0<\tau<1/2$. One $\theta>0$ works for every
pair of Bernoulli parameters whose entropies lie in $[\tau,1-\tau]$:
$H(p\star q)-H(q)\ge\theta$. No ordering of the parameters is required.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5, Lemma 16.5.10(2), p. 331, for ordered biases up to one half
and an open entropy band. Here $p,q$ are the two success probabilities, and their binary
entropies $H(p),H(q)$ in bits range over the closed band. -/
theorem exists_uniform_entropyBits_gap {τ : ℝ} (hτ : τ ∈ Ioo 0 (1 / 2)) :
    ∃ θ > 0, ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      entropyBits p ∈ Icc τ (1 - τ) → entropyBits q ∈ Icc τ (1 - τ) →
        θ ≤ entropyBits (xorProb p q) - entropyBits q := by
  let S := Icc (0 : ℝ) 1 ∩ entropyBits ⁻¹' Icc τ (1 - τ)
  let gain (x : ℝ × ℝ) := entropyBits (xorProb x.1 x.2) - entropyBits x.2
  have hH : Continuous entropyBits := binEntropy_continuous.div_const _
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Icc.preimage hH)
  have hpos {p q : ℝ} (hp : p ∈ S) (hq : q ∈ S) : 0 < gain (p, q) := by
    have hpH : 0 < entropyBits p := hτ.1.trans_le hp.2.1
    have hqH : entropyBits q < 1 := hq.2.2.trans_lt (sub_lt_self _ hτ.1)
    apply strict_gain _ hq.1
    · rintro rfl
      simp [entropyBits, log_two_pos.ne'] at hqH
    · refine ⟨hp.1.1.lt_of_ne (fun e ↦ ?_), hp.1.2.lt_of_ne (fun e ↦ ?_)⟩
      · simp [← e, entropyBits] at hpH
      · simp [e, entropyBits] at hpH
  by_cases hne : (S ×ˢ S).Nonempty
  · have hcont : Continuous gain := by unfold gain; fun_prop [xorProb]
    obtain ⟨x, hx, hmin⟩ := (hS.prod hS).exists_isMinOn hne hcont.continuousOn
    exact ⟨gain x, hpos hx.1 hx.2, fun p hp q hq hpH hqH ↦
      isMinOn_iff.mp hmin (p, q) ⟨⟨hp, hpH⟩, ⟨hq, hqH⟩⟩⟩
  · exact ⟨1, zero_lt_one, fun p hp q hq hpH hqH ↦
      (hne ⟨(p, q), ⟨hp, hpH⟩, ⟨hq, hqH⟩⟩).elim⟩

end MathlibExt.InformationTheory.BinaryXorEntropyGap
