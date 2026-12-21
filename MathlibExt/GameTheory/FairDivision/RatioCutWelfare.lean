/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # A sharp welfare certificate for splitting divisible goods between two agents -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RatioCutWelfare

open Finset

/-- **A ratio-cut certificate for the greatest smaller utility.** For each divisible good $i$, give
fraction $x_i$ to agent one and the remainder to agent two, with additive values $a_i,b_i$, real
numbers indexed by a finite type. Set $k_i=(1-t)a_i-tb_i$ for a threshold $0<t<1$. Suppose $x_i=1$
on positive $k_i$ and $x_i=0$ on negative $k_i$, all fractions are feasible, and the two utilities
agree at $M$. Then $M$ is the greatest smaller utility over all feasible splits, attained at $x$.
Equality for a competing split requires equal utilities and identical fractions on every strictly
ranked good. In particular the only freedom is on goods tied at the cutoff, and only while
preserving utility balance. The certificate itself needs no normalization of the two valuations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, compares each agent's
share with its proportional entitlement. The divisible-goods maximin certificate is proved here. -/
theorem optimal {I : Type*} [Fintype I] (a b x : I → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let A := fun (z : I → ℝ) => ∑ i, a i * z i; let B := fun (z : I → ℝ) => ∑ i, b i * (1 - z i)
    let k := fun i => (1 - t) * a i - t * b i
    (∀ i, x i ∈ Set.Icc 0 1) → (∀ i, (0 < k i → x i=1) ∧ (k i < 0 → x i=0)) → A x=B x →
      IsGreatest {u : ℝ | ∃ z : I → ℝ, (∀ i, z i ∈ Set.Icc 0 1) ∧ min (A z) (B z) = u} (A x) ∧
      ∀ z : I → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
        (min (A z) (B z) = A x ↔ A z=B z ∧ ∀ i, k i ≠ 0 → z i=x i) := by
  intro A B k feas cut eq
  suffices main : ∀ z : I → ℝ, (∀ i, z i ∈ Set.Icc 0 1) → min (A z) (B z) ≤ A x ∧
      (min (A z) (B z) = A x ↔ A z=B z ∧ ∀ i, k i ≠ 0 → z i=x i) by
    refine ⟨⟨⟨x, feas, by rw [← eq, min_self]⟩, ?_⟩, fun z box => (main z box).2⟩
    rintro u ⟨z, hz, rfl⟩; exact (main z hz).1
  intro z box
  have term (i : I) : 0 ≤ k i * (x i - z i) := by
    rcases lt_trichotomy (k i) 0 with neg|zero|pos
    · rw [(cut i).2 neg]; exact mul_nonneg_of_nonpos_of_nonpos neg.le (by linarith [(box i).1])
    · simp [zero]
    · rw [(cut i).1 pos]; exact mul_nonneg pos.le (sub_nonneg.mpr (box i).2)
  have id : A x - ((1 - t) * A z + t * B z) = ∑ i, k i * (x i - z i) := by
    have e : (1 - t) * A x + t * B x - ((1 - t) * A z + t * B z) = ∑ i, k i * (x i - z i) := by
      dsimp [A, B, k]; simp_rw [mul_sum]; rw [← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl; intro i _; ring
    linarith [congrArg (fun u : ℝ => t * u) eq]
  have nn := sum_nonneg (s := univ) (fun i _ => term i)
  have u := min_le_left (A z) (B z); have v := min_le_right (A z) (B z)
  have p := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr ht.2.le)
  have q := mul_le_mul_of_nonneg_left v ht.1.le
  refine ⟨by linarith,⟨?_, ?_⟩⟩
  · intro best; have d : (∑ i, k i * (x i - z i)) = 0 := by linarith
    constructor
    · rcases le_total (A z) (B z) with h | h
      · rw [min_eq_left h] at best; apply le_antisymm h; by_contra! lt
        nlinarith [mul_pos ht.1 (sub_pos.mpr lt)]
      · rw [min_eq_right h] at best; apply le_antisymm _ h; by_contra! lt
        nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr lt)]
    · intro i ne; have le := single_le_sum (fun j _ => term j) (mem_univ i); rw [d] at le
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm le (term i))).resolve_left ne)).symm
  · rintro ⟨bal, same⟩; have zero : (∑ i, k i * (x i - z i)) = 0 := by
      apply sum_eq_zero; intro i _; by_cases h : k i=0
      · simp [h]
      · simp [same i h]
    rw [bal, min_self]; linarith [congrArg (fun u : ℝ => t * u) bal]

/-- **Explicit fractional boundary of an equal-utility cut.** Give the higher-ranked goods
entirely to agent one and the lower-ranked goods entirely to agent two. Treat the boundary
good, or a tied group split in one common fraction, as a good with real values $a,b$ and
$a+b>0$. If the first agent currently has utility $H$ from the high group and the second
has utility $L$ from the low group, a balancing fraction in $[0,1]$ exists exactly when
$H≤L+b$ and $L≤H+a$. The unique balancing fraction is $(L+b-H)/(a+b)$ and gives common utility
$(bH+aL+ab)/(a+b)$. This solves the balance equation and checks feasibility only; it does not
construct a threshold. When the resulting feasible balanced cut also meets the sign conditions of
`optimal` for some interior threshold, that theorem shows the common utility is the maximin
value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, uses shares in a
divisible cake. The balancing test and interpolation formula for a boundary good are local. -/
theorem boundary (H L a b : ℝ) (positive : 0 < a + b) : let x := (L + b - H) / (a + b)
    (x ∈ Set.Icc (0 : ℝ) 1 ↔ H ≤ L + b ∧ L ≤ H + a) ∧
      (∀ y : ℝ, H + a * y = L + b * (1 - y) ↔ y=x) ∧
      H + a * x = (b * H + a * L + a * b) / (a + b) := by
  intro x; have id : x * (a + b) = L + b - H := div_mul_cancel₀ _ positive.ne'
  refine ⟨?_, ?_, ?_⟩
  · change (0 ≤ _ / (a + b) ∧ _ / (a + b) ≤ 1) ↔ _
    rw [le_div_iff₀ positive, div_le_one positive]
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  · intro y; change _ ↔ y=_ / (a + b); rw [eq_div_iff positive.ne']
    constructor <;> intro h <;> linarith
  · dsimp [x]; field_simp [positive.ne']; ring

end MathlibExt.GameTheory.RatioCutWelfare
