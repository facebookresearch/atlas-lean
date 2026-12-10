/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.InformationTheory.BinaryRelativeEntropy

/-!
# Binary relative entropy specification

Binary relative entropy on the closed unit square is the sum of the two extended
logarithmic terms, each strictly above negative infinity. On the open unit square it
equals the real logarithmic formula; its boundary values follow the limiting logarithmic
conventions; it equals the relative entropy between the Bernoulli laws; and it is
nonnegative.

## Main results

* `InformationTheory.binaryRelativeEntropyTerm`: the term `a * log (a / b)` for
  nonnegative real arguments, with a zero numerator contributing zero and a positive
  numerator over zero contributing infinity.
* `InformationTheory.binaryRelativeEntropy`: binary relative entropy in nats on the
  closed unit square.
* `InformationTheory.binaryRelativeEntropy_spec`: the specification above.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press,
2020, Definition 10.1 (https://tor-lattimore.com/downloads/book/book.pdf); Y. Polyanskiy
and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press,
2025 (prepublication version of 16 August 2024), Example 2.1, equation (2.6).
-/

@[expose] public section

namespace InformationTheory

/-- The term `a * log (a / b)` for nonnegative real arguments, with a zero
numerator contributing zero and a positive numerator over zero contributing infinity.

In Lattimore and Szepesvári, *Bandit Algorithms* (2020), Definition 10.1, the term is used for the
two pairs of Bernoulli probabilities `(p, q)` and `(1 - p, 1 - q)` with `p, q ∈ [0, 1]`. -/
noncomputable def binaryRelativeEntropyTerm (a b : ℝ) : EReal :=
  if a = 0 then 0 else if b = 0 then ⊤ else (a * Real.log (a / b) : ℝ)

/-- Binary relative entropy in nats on the closed unit square: for `p, q ∈ [0, 1]`,
`d(p, q) = T(p, q) + T(1 - p, 1 - q)`, where `T` is `binaryRelativeEntropyTerm`. -/
noncomputable def binaryRelativeEntropy (p q : unitInterval) : EReal :=
  binaryRelativeEntropyTerm p q +
    binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (q : ℝ))

private lemma term_ne_bot (a b : ℝ) : binaryRelativeEntropyTerm a b ≠ ⊥ := by
  unfold binaryRelativeEntropyTerm
  split_ifs
  · exact EReal.zero_ne_bot
  · exact (bot_lt_top).ne'
  · exact EReal.coe_ne_bot _

private lemma bot_lt_term (a b : ℝ) : ⊥ < binaryRelativeEntropyTerm a b :=
  bot_lt_iff_ne_bot.mpr (term_ne_bot a b)

private lemma mul_log_div_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hkl := mul_nonneg hy.le
    (InformationTheory.klFun_nonneg (div_nonneg hx.le hy.le))
  unfold InformationTheory.klFun at hkl
  have hcancel : y * (x / y) = x := by field_simp
  have e : y * ((x / y) * Real.log (x / y) + 1 - x / y)
      = x * Real.log (x / y) + (y - x) := by
    calc y * ((x / y) * Real.log (x / y) + 1 - x / y)
        = (y * (x / y)) * Real.log (x / y) + (y - y * (x / y)) := by ring
      _ = x * Real.log (x / y) + (y - x) := by rw [hcancel]
  rw [e] at hkl
  linarith

private lemma binary_gibbs {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    0 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  by_cases hp0' : p = 0
  · subst hp0'
    rw [zero_mul, zero_add, sub_zero, one_mul]
    apply Real.log_nonneg
    have hq1' : q < 1 := lt_of_le_of_ne hq1 (fun h => zero_ne_one (h1 h))
    have h10 : (0:ℝ) < 1 - q := by linarith
    rw [le_div_iff₀ h10, one_mul]
    linarith
  · by_cases hp1' : p = 1
    · subst hp1'
      rw [one_mul, sub_self, zero_mul, add_zero]
      apply Real.log_nonneg
      have hq0' : 0 < q := lt_of_le_of_ne' hq0 (fun h => one_ne_zero (h0 h))
      rw [le_div_iff₀ hq0', one_mul]
      exact hq1
    · have hp0'' : 0 < p := lt_of_le_of_ne' hp0 hp0'
      have hp1'' : p < 1 := lt_of_le_of_ne hp1 hp1'
      have hq0' : 0 < q := lt_of_le_of_ne' hq0 (fun h => hp0' (h0 h))
      have hq1' : q < 1 := lt_of_le_of_ne hq1 (fun h => hp1' (h1 h))
      have g1 : p - q ≤ p * Real.log (p / q) := mul_log_div_ge hp0'' hq0'
      have g2 : (1 - p) - (1 - q) ≤ (1 - p) * Real.log ((1 - p) / (1 - q)) :=
        mul_log_div_ge (by linarith) (by linarith)
      linarith

/-- Binary relative entropy is the sum of the two extended logarithmic terms,
each strictly above negative infinity. In the open unit square it equals the
real formula `p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`.
Its boundary values use the limiting logarithmic conventions: zero numerators
contribute zero, and positive numerators over zero contribute infinity.
It equals the relative entropy between the Bernoulli laws and is nonnegative.

Sources: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, Definition 10.1
(https://tor-lattimore.com/downloads/book/book.pdf); Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, Cambridge University Press,
2025 (prepublication version of 16 August 2024), Example 2.1, equation (2.6). -/
public theorem binaryRelativeEntropy_spec (p q : unitInterval) :
    (⊥ : EReal) < binaryRelativeEntropyTerm p q ∧
    (⊥ : EReal) < binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (q : ℝ)) ∧
    (⊥ : EReal) < binaryRelativeEntropy p q ∧
    (0 < (p : ℝ) → (p : ℝ) < 1 → 0 < (q : ℝ) → (q : ℝ) < 1 →
      binaryRelativeEntropy p q =
        (((p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) : ℝ) : EReal)) ∧
    binaryRelativeEntropy 0 q =
      (if q = 1 then ⊤ else (Real.log (1 / (1 - (q : ℝ))) : EReal)) ∧
    binaryRelativeEntropy 1 q =
      (if q = 0 then ⊤ else (Real.log (1 / (q : ℝ)) : EReal)) ∧
    binaryRelativeEntropy p 0 = (if p = 0 then 0 else ⊤) ∧
    binaryRelativeEntropy p 1 = (if p = 1 then 0 else ⊤) ∧
    binaryRelativeEntropy p q =
      (klDiv (ProbabilityTheory.bernoulliMeasure true false p)
        (ProbabilityTheory.bernoulliMeasure true false q) : EReal) ∧
    0 ≤ binaryRelativeEntropy p q
    := by
  have hT1 : (⊥ : EReal) < binaryRelativeEntropyTerm p q := bot_lt_term _ _
  have hT2 : (⊥ : EReal) < binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (q : ℝ)) :=
    bot_lt_term _ _
  have hsum : (⊥ : EReal) < binaryRelativeEntropy p q :=
    bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr ⟨hT1.ne', hT2.ne'⟩)
  have h0c : ((0 : unitInterval) : ℝ) = 0 := rfl
  have h1c : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hkl : binaryRelativeEntropy p q =
      (klDiv (ProbabilityTheory.bernoulliMeasure true false p)
        (ProbabilityTheory.bernoulliMeasure true false q) : EReal) := by
    have htop_iff := MathlibExt.InformationTheory.binaryRelativeEntropy_eq_top_iff p q
    by_cases htop : MathlibExt.InformationTheory.binaryRelativeEntropy p q = ⊤
    · have hLHS : binaryRelativeEntropy p q = ⊤ := by
        rcases htop_iff.mp htop with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
        · have hp0 : (p:ℝ) ≠ 0 := fun h => hp (Subtype.ext (by simpa [h0c] using h))
          have e1 : binaryRelativeEntropyTerm (p:ℝ) ((0 : unitInterval) : ℝ) = ⊤ := by
            unfold binaryRelativeEntropyTerm
            rw [ite_eq_right hp0, ite_eq_left h0c]
          unfold binaryRelativeEntropy
          rw [e1, EReal.top_add_of_ne_bot (term_ne_bot _ _)]
        · have hp1 : (1:ℝ) - (p:ℝ) ≠ 0 := by
            intro h
            have hpp : (p:ℝ) = 1 := by linarith
            exact hp (Subtype.ext (by simpa [h1c] using hpp))
          have e2 : binaryRelativeEntropyTerm (1 - (p:ℝ))
              (1 - ((1 : unitInterval) : ℝ)) = ⊤ := by
            unfold binaryRelativeEntropyTerm
            rw [ite_eq_right hp1,
              ite_eq_left (show (1:ℝ) - ((1 : unitInterval) : ℝ) = 0 by simp)]
          unfold binaryRelativeEntropy
          rw [e2, EReal.add_top_of_ne_bot (term_ne_bot _ _)]
      have hK : klDiv (ProbabilityTheory.bernoulliMeasure true false p)
          (ProbabilityTheory.bernoulliMeasure true false q) = ⊤ := htop
      rw [hLHS, hK, EReal.coe_ennreal_top]
    · have h0 : q = 0 → p = 0 := by
        intro hq
        by_contra hp
        exact htop (htop_iff.mpr (.inl ⟨hq, hp⟩))
      have h1 : q = 1 → p = 1 := by
        intro hq
        by_contra hp
        exact htop (htop_iff.mpr (.inr ⟨hq, hp⟩))
      have hfin := MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal p q h0 h1
      have hT1r : binaryRelativeEntropyTerm (p:ℝ) (q:ℝ) =
          (((p:ℝ) * Real.log ((p:ℝ)/(q:ℝ)) : ℝ) : EReal) := by
        unfold binaryRelativeEntropyTerm
        by_cases hp0 : (p:ℝ) = 0
        · rw [ite_eq_left hp0, hp0, zero_mul, EReal.coe_zero]
        · have hq0 : (q:ℝ) ≠ 0 := by
            intro h
            have hq : q = 0 := Subtype.ext (by simpa [h0c] using h)
            have hp : p = 0 := h0 hq
            exact hp0 (by rw [hp]; exact h0c)
          rw [ite_eq_right hp0, ite_eq_right hq0]
      have hT2r : binaryRelativeEntropyTerm (1 - (p:ℝ)) (1 - (q:ℝ)) =
          ((((1 - (p:ℝ)) * Real.log ((1 - (p:ℝ)) / (1 - (q:ℝ))) : ℝ)) : EReal) := by
        unfold binaryRelativeEntropyTerm
        by_cases hp1 : (1:ℝ) - (p:ℝ) = 0
        · rw [ite_eq_left hp1, hp1, zero_mul, EReal.coe_zero]
        · have hq1 : (1:ℝ) - (q:ℝ) ≠ 0 := by
            intro h
            have hqq : (q:ℝ) = 1 := by linarith
            have hq : q = 1 := Subtype.ext (by simpa [h1c] using hqq)
            have hp : p = 1 := h1 hq
            have hpp : (1:ℝ) - (p:ℝ) = 0 := by rw [hp]; simp
            exact hp1 hpp
          rw [ite_eq_right hp1, ite_eq_right hq1]
      have hLHS : binaryRelativeEntropy p q =
          ((((p:ℝ) * Real.log ((p:ℝ)/(q:ℝ)) +
            (1 - (p:ℝ)) * Real.log ((1 - (p:ℝ)) / (1 - (q:ℝ))) : ℝ)) : EReal) := by
        unfold binaryRelativeEntropy
        rw [hT1r, hT2r, ← EReal.coe_add]
      have hK : klDiv (ProbabilityTheory.bernoulliMeasure true false p)
          (ProbabilityTheory.bernoulliMeasure true false q) =
          ENNReal.ofReal ((p:ℝ) * Real.log ((p:ℝ)/(q:ℝ)) +
            (1 - (p:ℝ)) * Real.log ((1 - (p:ℝ)) / (1 - (q:ℝ)))) := hfin
      have hnn : 0 ≤ (p:ℝ) * Real.log ((p:ℝ)/(q:ℝ)) +
          (1 - (p:ℝ)) * Real.log ((1 - (p:ℝ)) / (1 - (q:ℝ))) := by
        refine binary_gibbs p.2.1 p.2.2 q.2.1 q.2.2 ?_ ?_
        · intro h
          have hq : q = 0 := Subtype.ext (by simpa [h0c] using h)
          have hp : p = 0 := h0 hq
          rw [hp]
          exact h0c
        · intro h
          have hq : q = 1 := Subtype.ext (by simpa [h1c] using h)
          have hp : p = 1 := h1 hq
          rw [hp]
          exact h1c
      rw [hLHS, hK, EReal.coe_ennreal_ofReal, max_eq_left hnn]
  refine ⟨hT1, hT2, hsum, ?_, ?_, ?_, ?_, ?_, hkl, hkl ▸ EReal.coe_ennreal_nonneg _⟩
  · intro hp0 hp1 hq0 hq1
    have hp0' : (p : ℝ) ≠ 0 := ne_of_gt hp0
    have hq0' : (q : ℝ) ≠ 0 := ne_of_gt hq0
    have hp1' : (1 : ℝ) - (p : ℝ) ≠ 0 := by
      intro h
      exact (ne_of_lt hp1) (by linarith)
    have hq1' : (1 : ℝ) - (q : ℝ) ≠ 0 := by
      intro h
      exact (ne_of_lt hq1) (by linarith)
    unfold binaryRelativeEntropy binaryRelativeEntropyTerm
    rw [ite_eq_right hp0', ite_eq_right hq0', ite_eq_right hp1', ite_eq_right hq1']
    exact (EReal.coe_add _ _).symm
  · by_cases hq : q = 1
    · subst hq
      rw [ite_eq_left rfl]
      have e1 : binaryRelativeEntropyTerm ((0 : unitInterval) : ℝ)
          ((1 : unitInterval) : ℝ) = 0 := by
        unfold binaryRelativeEntropyTerm
        rw [ite_eq_left h0c]
      have e2 : binaryRelativeEntropyTerm (1 - ((0 : unitInterval) : ℝ))
          (1 - ((1 : unitInterval) : ℝ)) = ⊤ := by
        unfold binaryRelativeEntropyTerm
        rw [h0c, h1c, ite_eq_right (show (1:ℝ) - 0 ≠ 0 by norm_num),
          ite_eq_left (show (1:ℝ) - 1 = 0 by norm_num)]
      unfold binaryRelativeEntropy
      rw [e1, e2, zero_add]
    · rw [ite_eq_right hq]
      have hq1 : (1:ℝ) - (q:ℝ) ≠ 0 := by
        intro h
        have hqq : (q:ℝ) = 1 := by linarith
        exact hq (Subtype.ext (by simpa [h1c] using hqq))
      have e1 : binaryRelativeEntropyTerm ((0 : unitInterval) : ℝ) (q : ℝ) = 0 := by
        unfold binaryRelativeEntropyTerm
        rw [ite_eq_left h0c]
      have e2 : binaryRelativeEntropyTerm (1 - ((0 : unitInterval) : ℝ)) (1 - (q : ℝ)) =
          ((Real.log (1 / (1 - (q : ℝ))) : ℝ) : EReal) := by
        unfold binaryRelativeEntropyTerm
        rw [h0c, ite_eq_right (show (1:ℝ) - 0 ≠ 0 by norm_num), ite_eq_right hq1,
          show (1:ℝ) - 0 = 1 by norm_num, one_mul]
      unfold binaryRelativeEntropy
      rw [e1, e2, zero_add]
  · by_cases hq : q = 0
    · subst hq
      rw [ite_eq_left rfl]
      have e1 : binaryRelativeEntropyTerm ((1 : unitInterval) : ℝ)
          ((0 : unitInterval) : ℝ) = ⊤ := by
        unfold binaryRelativeEntropyTerm
        rw [h1c, ite_eq_right (show (1:ℝ) ≠ 0 by norm_num), ite_eq_left h0c]
      have e2 : binaryRelativeEntropyTerm (1 - ((1 : unitInterval) : ℝ))
          (1 - ((0 : unitInterval) : ℝ)) = 0 := by
        unfold binaryRelativeEntropyTerm
        rw [ite_eq_left (show (1:ℝ) - ((1 : unitInterval) : ℝ) = 0 by simp)]
      unfold binaryRelativeEntropy
      rw [e1, e2, add_zero]
    · rw [ite_eq_right hq]
      have hq0 : (q:ℝ) ≠ 0 := fun h => hq (Subtype.ext (by simpa [h0c] using h))
      have e1 : binaryRelativeEntropyTerm ((1 : unitInterval) : ℝ) (q : ℝ) =
          ((Real.log (1 / (q : ℝ)) : ℝ) : EReal) := by
        unfold binaryRelativeEntropyTerm
        rw [h1c, ite_eq_right (show (1:ℝ) ≠ 0 by norm_num), ite_eq_right hq0, one_mul]
      have e2 : binaryRelativeEntropyTerm (1 - ((1 : unitInterval) : ℝ))
          (1 - (q : ℝ)) = 0 := by
        unfold binaryRelativeEntropyTerm
        rw [ite_eq_left (show (1:ℝ) - ((1 : unitInterval) : ℝ) = 0 by simp)]
      unfold binaryRelativeEntropy
      rw [e1, e2, add_zero]
  · by_cases hp : p = 0
    · subst hp
      rw [ite_eq_left rfl]
      have e1 : binaryRelativeEntropyTerm ((0 : unitInterval) : ℝ)
          ((0 : unitInterval) : ℝ) = 0 := by
        unfold binaryRelativeEntropyTerm
        rw [ite_eq_left h0c]
      have e2 : binaryRelativeEntropyTerm (1 - ((0 : unitInterval) : ℝ))
          (1 - ((0 : unitInterval) : ℝ)) = 0 := by
        unfold binaryRelativeEntropyTerm
        rw [h0c, ite_eq_right (show (1:ℝ) - 0 ≠ 0 by norm_num),
          ite_eq_right (show (1:ℝ) - 0 ≠ 0 by norm_num)]
        have hlog : Real.log ((1 - (0:ℝ)) / (1 - 0)) = 0 := by
          rw [show ((1:ℝ) - 0) / (1 - 0) = 1 by norm_num, Real.log_one]
        rw [hlog, mul_zero, EReal.coe_zero]
      unfold binaryRelativeEntropy
      rw [e1, e2, add_zero]
    · rw [ite_eq_right hp]
      have hp0 : (p:ℝ) ≠ 0 := fun h => hp (Subtype.ext (by simpa [h0c] using h))
      have e1 : binaryRelativeEntropyTerm (p:ℝ) ((0 : unitInterval) : ℝ) = ⊤ := by
        unfold binaryRelativeEntropyTerm
        rw [ite_eq_right hp0, ite_eq_left h0c]
      unfold binaryRelativeEntropy
      rw [e1, EReal.top_add_of_ne_bot (term_ne_bot _ _)]
  · by_cases hp : p = 1
    · subst hp
      rw [ite_eq_left rfl]
      have e1 : binaryRelativeEntropyTerm ((1 : unitInterval) : ℝ)
          ((1 : unitInterval) : ℝ) = 0 := by
        unfold binaryRelativeEntropyTerm
        rw [h1c, ite_eq_right (show (1:ℝ) ≠ 0 by norm_num),
          ite_eq_right (show (1:ℝ) ≠ 0 by norm_num)]
        rw [show (1:ℝ) / 1 = 1 by norm_num, Real.log_one, mul_zero, EReal.coe_zero]
      have e2 : binaryRelativeEntropyTerm (1 - ((1 : unitInterval) : ℝ))
          (1 - ((1 : unitInterval) : ℝ)) = 0 := by
        unfold binaryRelativeEntropyTerm
        rw [ite_eq_left (show (1:ℝ) - ((1 : unitInterval) : ℝ) = 0 by simp)]
      unfold binaryRelativeEntropy
      rw [e1, e2, add_zero]
    · rw [ite_eq_right hp]
      have hp1 : (1:ℝ) - (p:ℝ) ≠ 0 := by
        intro h
        have hpp : (p:ℝ) = 1 := by linarith
        exact hp (Subtype.ext (by simpa [h1c] using hpp))
      have e2 : binaryRelativeEntropyTerm (1 - (p:ℝ))
          (1 - ((1 : unitInterval) : ℝ)) = ⊤ := by
        unfold binaryRelativeEntropyTerm
        rw [ite_eq_right hp1, ite_eq_left (show (1:ℝ) - ((1 : unitInterval) : ℝ) = 0 by simp)]
      unfold binaryRelativeEntropy
      rw [e2, EReal.add_top_of_ne_bot (term_ne_bot _ _)]

end InformationTheory
