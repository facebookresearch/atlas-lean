/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Financing compensation inside a threshold-list alliance -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AlliedListCompensation
open Finset

/-- **Keeping established lists whole after an electoral alliance.** Parties in a finite
set previously received vote-proportional seats alongside qualified outside votes $u$.
An alliance admits a further mass $n$ of votes previously below the representation
threshold. Provisional seats are shared proportionally on the enlarged base. Established
party $i$ may receive a nonnegative supplement $t_i$ financed solely from a fraction
$f$ of the newcomers' provisional seats. Divisible seat shares and weak consent are used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, defines voting
outcomes from profiles. The divisible-list compensation rule is defined here. -/
def Accepts {I : Type*} [Fintype I] (v : I → ℝ) (u n f : ℝ) (t : I → ℝ) :=
  let E := ∑ i, v i; let P := u + E
  (∀ i, 0 ≤ t i ∧ v i / P ≤ v i / (P + n) + t i) ∧ ∑ i, t i ≤ f * (n / (P + n))

/-- **Unanimous consent costs a fraction independent of newly admitted votes.** Assume
nonnegative established vote weights of positive total $E$, positive outside mass $u$
and positive newly qualified mass $n$. Put $P=u+E$. Pooling increases the alliance's
aggregate share by $un/(P(P+n))$. Although its total rises, every established list with
positive weight loses provisional seats. All established lists can be made whole exactly
when the transferable fraction of new seats is at least $E/P$, regardless of $n$.
At that minimal fraction each supplement is uniquely $v_i n/(P(P+n))$ and the newcomers
keep exactly the alliance's total gain. No claims about rounding seats to integers or
about separate incorporation of ineligible votes are made.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes a voting
rule. The threshold-list pooling and exact internal compensation bill are proved here. -/
theorem alliance {I : Type*} [Fintype I] (v : I → ℝ) (u n : ℝ) (votes : ∀ i, 0 ≤ v i)
    (est : 0 < ∑ i, v i) (outside : 0 < u) (admitted : 0 < n) :
    let E := ∑ i, v i; let P := u + E; let f := E / P
    let cash := fun i => v i * n / (P * (P + n)); let gain := u * n / (P * (P + n))
    (E + n) / (P + n) - E / P=gain ∧ 0 < gain ∧ f ∈ Set.Ioo 0 1 ∧
      (∀ i, v i / P - v i / (P + n)=cash i ∧ (0 < cash i ↔ 0 < v i)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, (∃ t, Accepts v u n x t) ↔ f ≤ x) ∧
      (∀ t, Accepts v u n f t ↔ t=cash) ∧ n / (P + n) - (∑ i, cash i)=gain := by
  classical
  intro E P f cash gain
  have p : 0 < P := add_pos outside est; have d := add_pos p admitted
  have den := mul_pos p d; have share := div_pos admitted d
  have split i : v i / P - v i / (P + n)=cash i := by dsimp [cash]; field_simp [p.ne', d.ne']; ring
  have nn i : 0 ≤ cash i := div_nonneg (mul_nonneg (votes i) admitted.le) den.le
  have sum : ∑ i, cash i=f * (n / (P + n)) := by
    dsimp [cash, f]; rw [← sum_div,← sum_mul]
    change E * n / (P * (P + n))=_; field_simp [p.ne', d.ne']
  have form x t : Accepts v u n x t ↔ (∀ i, cash i ≤ t i) ∧ ∑ i, t i ≤ x * (n / (P + n)) := by
    dsimp only [Accepts]; change ((∀ i, 0 ≤ t i ∧ v i / P ≤ v i / (P + n) + t i) ∧ _) ↔ _
    constructor
    · rintro ⟨ok, bud⟩; exact ⟨fun i => by linarith only [(ok i).2, split i], bud⟩
    · rintro ⟨ok, bud⟩
      exact ⟨fun i => ⟨(nn i).trans (ok i), by linarith only [ok i, split i]⟩, bud⟩
  have totalGain : (E + n) / (P + n) - E / P=gain := by
    dsimp [gain]; field_simp [p.ne', d.ne']; dsimp [P]; ring
  refine ⟨totalGain, div_pos (mul_pos outside admitted) den,
    ⟨div_pos est p, (div_lt_one p).2 (by dsimp [P]; linarith)⟩, ?_, ?_, ?_, ?_⟩
  · intro i; refine ⟨split i, ?_⟩; change 0 < v i * n / (P * (P + n)) ↔ _
    rw [div_pos_iff_of_pos_right den, mul_pos_iff_of_pos_right admitted]
  · intro x _; constructor
    · rintro ⟨t, h⟩; obtain ⟨ok, bud⟩ := (form x t).1 h
      have enough := (sum_le_sum (fun i (_ : i ∈ univ) => ok i)).trans bud
      rw [sum] at enough; exact (mul_le_mul_iff_left₀ share).1 enough
    · intro ok; exact ⟨cash, (form x cash).2 ⟨fun _ => le_rfl, by rw [sum]; gcongr⟩⟩
  · intro t; rw [form]; constructor
    · rintro ⟨ok, bud⟩; funext j; apply le_antisymm _ (ok j); by_contra! more
      have excess :=  sum_lt_sum (fun i (_ : i ∈ univ) => ok i) ⟨j, mem_univ _, more⟩
      rw [sum] at excess; linarith only [excess, bud]
    · rintro rfl; exact ⟨fun _ => le_rfl, sum.le⟩
  · rw [sum]; dsimp [gain, f]; field_simp [p.ne', d.ne']; dsimp [P]; ring

end MathlibExt.GameTheory.AlliedListCompensation
