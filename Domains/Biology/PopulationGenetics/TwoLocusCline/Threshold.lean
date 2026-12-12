/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoLocusCline.Neumann
public import Mathlib.Basic.ENNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Critical selection strengths of the three vertex modes -/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Domains.Biology.PopulationGenetics.TwoLocusCline

/-- Change the first allele and leave the second allele alone.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, (4.6) and (4.15)](https://arxiv.org/abs/1808.03665v2). -/
def flipFirst (j : Gamete) : Gamete := (!j.1, j.2)

/-- Change the second allele and leave the first allele alone.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, (4.6) and (4.15)](https://arxiv.org/abs/1808.03665v2). -/
def flipSecond (j : Gamete) : Gamete := (j.1, !j.2)

/-- The two adjacent vertices are exactly the two single-allele flips.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.6)](https://arxiv.org/abs/1808.03665v2).

The equivalence is checked on the four gamete labels. -/
theorem neighbor_iff (j k : Gamete) : Neighbor j k ↔ k = flipFirst j ∨ k = flipSecond j := by
  obtain ⟨i,j⟩ := j
  obtain ⟨k,l⟩ := k
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [Neighbor, flipFirst, flipSecond, opposite]

/-- The single-allele contrasts are signed copies of the respective selection coefficient;
flipping both gives the sum of those two contrasts.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equations (2.15), (4.1) and (4.15)](https://arxiv.org/abs/1808.03665v2).

The three expressions follow by subtraction of the additive scores. -/
theorem contrast_flips (a b : ℝ) (j : Gamete) :
    contrast a b (flipFirst j) j = (if j.1 then -a else a) ∧
    contrast a b (flipSecond j) j = (if j.2 then -b else b) ∧
    contrast a b (opposite j) j =
      contrast a b (flipFirst j) j + contrast a b (flipSecond j) j := by
  obtain ⟨i,j⟩ := j
  refine ⟨?_, ?_, ?_⟩ <;>
    cases i <;> cases j <;> simp [contrast, score, flipFirst, flipSecond, opposite] <;> ring

/-- Invasion weight as a spatial function, with invading gamete first.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.1)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def weight {n : ℕ} (a b : Space n → ℝ) (k j : Gamete) : Space n → ℝ :=
  fun x => contrast (a x) (b x) k j

/-- Averaging a signed invasion weight agrees with taking the contrast of the two mean
allelic effects. The integrability hypotheses are the domain of linearity of the real integral.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, (2.15), (3.3) and (4.1)](https://arxiv.org/abs/1808.03665v2).

The equality is derived here by linearity for each Boolean allele pair. -/
theorem average_weight {n : ℕ} (H : Habitat n) (a b : Space n → ℝ)
    (ha : IntegrableOn a H.region) (hb : IntegrableOn b H.region) (k j : Gamete) :
    average H (weight a b k j) = contrast (average H a) (average H b) k j := by
  have hlin (x y : ℝ) : contrast x y k j =
      contrast 1 0 k j * x + contrast 0 1 k j * y := by
    obtain ⟨k₁,k₂⟩ := k
    obtain ⟨j₁,j₂⟩ := j
    cases k₁ <;> cases k₂ <;> cases j₁ <;> cases j₂ <;>
      norm_num [contrast, score] <;> ring
  have hw : weight a b k j =
      fun x => contrast 1 0 k j * a x + contrast 0 1 k j * b x := funext fun x => hlin (a x) (b x)
  rw [hw, average, integral_add (ha.const_mul _) (hb.const_mul _),
    integral_const_mul, integral_const_mul, hlin (average H a) (average H b)]
  unfold average
  ring

/-- The resident has strictly greater spatial mean score than either one-allele neighbor.
Here `a,b` denote the two spatially averaged selection coefficients: by linearity of the
integral, `score a b` is then the vector of averaged gamete scores.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, (2.15), (3.3) and (4.9)](https://arxiv.org/abs/1808.03665v2). -/
def Best (a b : ℝ) (j : Gamete) : Prop := ∀ k, Neighbor j k → 0 > contrast a b k j

/-- Adding the two negative one-allele contrasts also makes the complementary contrast
strictly negative. Thus the generic hypothesis does imply a unique highest mean gamete.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equations (4.8a)–(4.9)](https://arxiv.org/abs/1808.03665v2).

The conclusion follows by splitting the nonresident gametes into neighbors and the complement. -/
theorem best_lt_all {a b : ℝ} {j : Gamete} (h : Best a b j) {k : Gamete} (hk : k ≠ j) :
    contrast a b k j < 0 := by
  by_cases he : k = opposite j
  · obtain ⟨_,_,ho⟩ := contrast_flips a b j
    rw [he, ho]
    exact add_neg (h _ ((neighbor_iff _ _).2 (Or.inl rfl)))
      (h _ ((neighbor_iff _ _).2 (Or.inr rfl)))
  · exact h k ⟨hk, he⟩

/-- The best-mean condition picks the favorable allele at each locus separately. Both
mean effects must be nonzero; this is a statement about means, not pointwise advantages.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, (2.15) and (4.8)–(4.9)](https://arxiv.org/abs/1808.03665v2).

The equivalence follows by testing the two single-allele flips. -/
theorem best_iff (a b : ℝ) (j : Gamete) : Best a b j ↔
    (0 < if j.1 then a else -a) ∧ (0 < if j.2 then b else -b) := by
  obtain ⟨h₁,h₂,_⟩ := contrast_flips a b j
  constructor
  · intro h
    have hfirst := h _ ((neighbor_iff _ _).2 (Or.inl rfl))
    have hsecond := h _ ((neighbor_iff _ _).2 (Or.inr rfl))
    rw [h₁] at hfirst
    rw [h₂] at hsecond
    refine ⟨?_, ?_⟩
    · cases hj : j.1 <;> simp_all
    · cases hj : j.2 <;> simp_all
  · rintro ⟨ha,hb⟩ k hk
    rcases (neighbor_iff j k).1 hk with rfl | rfl
    · rw [h₁]
      cases hj : j.1 <;> simp_all
    · rw [h₂]
      cases hj : j.2 <;> simp_all

/-- Every other resident has a neighboring invader of strictly positive mean when the
best-mean condition holds. This invader changes only one allele, even if the best gamete
itself is the complement of the resident.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, proof of Theorem 4.4(a)](https://arxiv.org/abs/1808.03665v2).

The invader is chosen by flipping any mismatched allele. -/
theorem better_neighbor_of_best {a b : ℝ} {i j : Gamete} (h : Best a b i) (hji : j ≠ i) :
    ∃ k, Neighbor j k ∧ 0 < contrast a b k j := by
  obtain ⟨ha,hb⟩ := (best_iff a b i).1 h
  obtain ⟨h₁,h₂,_⟩ := contrast_flips a b j
  by_cases hh : j.1 = i.1
  · have hh' : j.2 ≠ i.2 := fun he => hji (Prod.ext hh he)
    refine ⟨flipSecond j, (neighbor_iff _ _).2 (Or.inr rfl), ?_⟩
    rw [h₂]
    cases hj : j.2 <;> cases hi : i.2 <;> simp_all
  · refine ⟨flipFirst j, (neighbor_iff _ _).2 (Or.inl rfl), ?_⟩
    rw [h₁]
    cases hj : j.1 <;> cases hi : i.1 <;> simp_all

/-- If one mean allelic effect vanishes, every resident has an adjacent gamete with the
same mean. This includes the fully tied case when both means vanish.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.8b) and Proposition 4.8](https://arxiv.org/abs/1808.03665v2).

A zero-mean allelic effect makes the corresponding one-allele flip neutral in spatial mean. -/
theorem tied_neighbor {a b : ℝ} (h : a = 0 ∨ b = 0) (j : Gamete) :
    ∃ k, Neighbor j k ∧ contrast a b k j = 0 := by
  obtain ⟨h₁,h₂,_⟩ := contrast_flips a b j
  rcases h with h | h
  · refine ⟨flipFirst j, (neighbor_iff _ _).2 (Or.inl rfl), ?_⟩
    rw [h₁, h]
    simp
  · refine ⟨flipSecond j, (neighbor_iff _ _).2 (Or.inr rfl), ?_⟩
    rw [h₂, h]
    simp

/-- The critical strength of one branch is the infimum of positive strengths at which
its eigenvalue, including the recombination shift, is strictly negative. If the branch
never destabilizes, the threshold is infinity (not a default real value).

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equations (3.8) and (4.14)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def cutoff (μ : ℝ → ℝ) (penalty : ℝ) : ℝ≥0∞ :=
  sInf {z | ∃ lam : ℝ, 0 < lam ∧ μ lam + penalty < 0 ∧ z = ENNReal.ofReal lam}

/-- Increasing a branch's damping raises (or leaves unchanged) its critical strength.
This needs no concavity assumption and includes the case of an infinite threshold.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.14) and Remark 4.5](https://arxiv.org/abs/1808.03665v2).

The monotonicity follows by inclusion of the negative-mode sets. -/
theorem cutoff_mono (μ : ℝ → ℝ) : Monotone (cutoff μ) := by
  intro p q hpq
  apply le_sInf
  rintro z ⟨lam,hlam,hn,rfl⟩
  exact sInf_le ⟨lam, hlam, lt_of_le_of_lt (add_le_add_right hpq _) hn, rfl⟩

/-- The smallest of the two undamped neighbor eigenvalues and the shifted complementary
one. This convention uses `+ρ`, opposite to the sign of the reaction damping term.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.14b)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def leastMode {n : ℕ} (H : Habitat n) (a b : Space n → ℝ) (lam ρ : ℝ)
    (j : Gamete) : ℝ :=
  min (min (principal H (weight a b (flipFirst j) j) lam)
    (principal H (weight a b (flipSecond j) j) lam))
    (principal H (weight a b (opposite j) j) lam + ρ)

/-- Critical strength of a monomorphic state: the smaller of the two fixed neighbor
thresholds and the threshold of the recombination-damped complementary mode.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.14a)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def critical {n : ℕ} (H : Habitat n) (a b : Space n → ℝ) (j : Gamete)
    (ρ : ℝ) : ℝ≥0∞ :=
  min (min (cutoff (principal H (weight a b (flipFirst j) j)) 0)
    (cutoff (principal H (weight a b (flipSecond j) j)) 0))
    (cutoff (principal H (weight a b (opposite j) j)) ρ)

/-- The overall monomorphic threshold is nondecreasing in recombination, even when one
branch has infinite threshold. The two neighboring modes need not change at all.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.14a) and Remark 4.5](https://arxiv.org/abs/1808.03665v2).

This is the finite minimum monotonicity argument on the extended thresholds. -/
theorem critical_mono {n : ℕ} (H : Habitat n) (a b : Space n → ℝ) (j : Gamete) :
    Monotone (critical H a b j) := by
  intro r s hrs
  exact min_le_min le_rfl (cutoff_mono _ hrs)

end Domains.Biology.PopulationGenetics.TwoLocusCline
