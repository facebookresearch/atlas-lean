/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Joint service promises in the cutoff channel game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ChannelCoalitionGuarantees
open Finset

/-- **Simultaneous delivery guarantees.** Nonmembers of a coalition keep their total
sending rate $o$ fixed on a unit channel. Each coalition member chooses a rate between
zero and one. All packets have the same success fraction, the positive part of one minus
aggregate load. A promise to each member is a lower bound on its delivered rate, not an
average over members. A fully loaded or overloaded channel delivers nothing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.5.1, p. 90, gives the individual
payoff. Joint service promises with nonmembers held fixed are defined here. -/
def serves {I : Type*} [Fintype I] (o : ℝ) (d x : I → ℝ) :=
  (∀ i, x i ∈ Set.Icc 0 1) ∧ ∀ i, d i ≤ x i * max 0 (1 - o-∑ j, x j)

/-- **All sending totals meeting a fixed vector of positive service promises.** Suppose
$o≥0$, every member's promise is positive, and the coalition is finite and nonempty.
Write $D$ for total promised service and $s=1-o$. A sending total $t$ is feasible exactly
when $0≤t≤s$ and $D≤t(s-t)$. Some rate vector works exactly when $s>0$ and $4D≤s^2$.
When $s>0$, the greatest common multiple of the promises that the coalition can satisfy
is $s^2/(4D)$. At that multiple the only possible sending rate of member $i$ is
$s d_i/(2D)$; in particular, the coalition must use exactly half the residual capacity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.5.1, p. 90, studies individual
incentives. The vector feasibility criterion and unique joint guarantee are derived here. -/
theorem guarantees {I : Type*} [Fintype I] [Nonempty I] (o : ℝ) (outside : 0 ≤ o)
    (d : I → ℝ) (pos : ∀ i, 0 < d i) :
    let D := ∑ i, d i; let s := 1 - o; let M := s ^ 2 / (4 * D)
    let X := fun i => s / 2 * (d i / D)
    (∀ t, (∃ x, serves o d x ∧ ∑ i, x i=t) ↔ t ∈ Set.Icc 0 s ∧ D ≤ t * (s - t)) ∧
      ((∃ x, serves o d x) ↔ 0 < s ∧ 4 * D ≤ s ^ 2) ∧
      (0 < s → IsGreatest {m | ∃ x, serves o (fun i => m * d i) x} M ∧
        ∀ x, serves o (fun i => M * d i) x ↔ x=X) := by
  intro D s M X
  have dp : 0 < D := sum_pos (fun i _ => pos i) univ_nonempty
  have share i : d i ≤ D := single_le_sum (fun j _ => (pos j).le) (mem_univ i)
  have prop t : ∑ i, t * (d i / D)=t := by
    rw [← mul_sum,← sum_div]; change t * (D / D)=t; simp [dp.ne']
  have mass {m : ℝ} {x : I → ℝ} (ok : serves o (fun i => m * d i) x) :
      m * D ≤ (∑ i, x i) * max 0 (s-∑ i, x i) := by
    rw [show m * D=∑ i, m * d i by dsimp [D]; rw [mul_sum], sum_mul]
    exact sum_le_sum (fun i _ => ok.2 i)
  have box t (ht : t ∈ Set.Icc 0 s) i : t * (d i / D) ∈ Set.Icc 0 1 := by
    have h := div_nonneg (pos i).le dp.le; have one := (div_le_one dp).2 (share i)
    refine ⟨mul_nonneg ht.1 h, ?_⟩; have lim : t ≤ 1 := by dsimp [s] at ht; linarith [ht.2]
    exact (mul_le_mul_of_nonneg_left one ht.1).trans (by simpa using lim)
  have fiber t : (∃ x, serves o d x ∧ ∑ i, x i=t) ↔ t ∈ Set.Icc 0 s ∧ D ≤ t * (s - t) := by
    constructor
    · rintro ⟨x, ok, rfl⟩; have h := mass (m := 1) (x := x) (by simpa using ok)
      rw [one_mul] at h; have nt := sum_nonneg (fun i (_ : i ∈ univ) => (ok.1 i).1)
      rcases le_total (s-∑ i, x i) 0 with lo|lo
      · rw [max_eq_left lo, mul_zero] at h; linarith only [dp, h]
      · rw [max_eq_right lo] at h; exact ⟨⟨nt, by linarith⟩, h⟩
    · rintro ⟨ht, h⟩; refine ⟨fun i => t * (d i / D),⟨box t ht, ?_⟩, prop t⟩; intro i
      rw [prop, max_eq_right (sub_nonneg.mpr ht.2)];
      have k := mul_le_mul_of_nonneg_right h (div_nonneg (pos i).le dp.le)
      have can := div_mul_cancel₀ (d i) dp.ne'; linarith only [k, can]
  refine ⟨fiber,⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, ok⟩; obtain ⟨z, k⟩ := (fiber _).1 ⟨x, ok, rfl⟩
    constructor
    · by_contra! h; have : ∑ i, x i=0 := by linarith [z.1, z.2]
      rw [this, zero_mul] at k; linarith
    · nlinarith only [k, sq_nonneg (s - 2*∑ i, x i)]
  · rintro ⟨sp, limit⟩
    obtain ⟨x, ok, _⟩ := (fiber (s / 2)).2 ⟨⟨by linarith, by linarith⟩, by linarith⟩
    exact ⟨x, ok⟩
  · intro sp; have mp : 0 < M := div_pos (sq_pos_of_pos sp) (by linarith)
    have eqM : M * (4 * D)=s ^ 2 := div_mul_cancel₀ _ (by positivity)
    have xsum : ∑ i, X i=s / 2 := prop _
    have hits i : X i * (s / 2)=M * d i := by dsimp [X, M]; ring
    have yes : serves o (fun i => M * d i) X := by
      refine ⟨box _ ⟨by linarith, by linarith⟩, ?_⟩; intro i; rw [xsum]
      change _ ≤ X i * max 0 (s - s / 2)
      rw [show s - s / 2=s / 2 by ring, max_eq_right (by linarith), hits]
    have capacity {m x} (ok : serves o (fun i => m * d i) x) (pm : 0 < m) :
        (∑ i, x i) ≤ s ∧ m * D ≤ (∑ i, x i) * (s-∑ i, x i) := by
      have h := mass ok; rcases le_total (s-∑ i, x i) 0 with l|l
      · rw [max_eq_left l, mul_zero] at h; linarith only [h, mul_pos pm dp]
      · rw [max_eq_right l] at h; exact ⟨by linarith, h⟩
    refine ⟨⟨⟨X, yes⟩, ?_⟩, ?_⟩
    · rintro m ⟨x, ok⟩; by_contra! ne; have h := (capacity ok (mp.trans ne)).2
      nlinarith only [h, eqM, sq_nonneg (s - 2*∑ i, x i), mul_pos (sub_pos.mpr ne) dp]
    · intro x; constructor
      · intro ok; have bound := (capacity ok mp).2
        have sum : ∑ i, x i=s / 2 := by nlinarith only [bound, eqM, sq_nonneg (s - 2*∑ i, x i)]
        have le i : X i ≤ x i := by
          have h := ok.2 i; rw [sum] at h; change M * d i ≤ x i * max 0 (s - s / 2) at h
          rw [show s - s / 2=s / 2 by ring, max_eq_right (by linarith),← hits] at h
          exact (mul_le_mul_iff_left₀ (by linarith : 0 < s / 2)).1 h
        have zero : ∑ i, (x i - X i)=0 := by rw [sum_sub_distrib, sum, xsum, sub_self]
        have all := (sum_eq_zero_iff_of_nonneg
          (fun i (_ : i ∈ univ) => sub_nonneg.mpr (le i))).1 zero
        funext i; exact sub_eq_zero.mp (all i (mem_univ _))
      · rintro rfl; exact yes

end MathlibExt.GameTheory.ChannelCoalitionGuarantees
