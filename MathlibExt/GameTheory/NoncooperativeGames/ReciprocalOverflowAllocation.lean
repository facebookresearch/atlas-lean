/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Buying reciprocal overflow rights at two clubs -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReciprocalOverflowAllocation

/-- **Mean service after trying the two overflow links.** Place $x$ of one unit
of divisible capacity at the first club and $1-x$ at the second. Local demands
are independent unit-uniform draws. Serve both locally first, then try to send
unserved demand to any spare capacity at the other club. The link from the first
club's spare capacity to the second club's visitors works with probability $p$;
the reverse works with probability $r$, independently of demand. Local service
contributes $1-[x²+(1-x)²]/2$ in expectation. The mean potential fills in the
two directions are $x³/3$ and $(1-x)³/3$, respectively.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the independent
randomization convention. The overflow rule is specified here. -/
def served (p r x : ℝ) := 1 - (x ^ 2 + (1 - x) ^ 2) / 2 + (p * x ^ 3 + r * (1 - x) ^ 3) / 3

/-- **Concentrating the entire overflow budget on one link is uniquely best up to reversal.**
Fix $0<u<1$. Before demands are drawn, allocate both the unit capacity and a
budget $1-u²$ of transfer probability between directions. Exactly two choices
maximize expected fills: allocate the whole link budget in one direction and put
$1/(1+u)$ of capacity at the supplying end. The loss against perfect pooling is
$u²/[3(1+u)²]$. If the link orientation is instead assigned adversarially after
capacity has been placed, equal capacity is uniquely best. Its guarantee depends
only on the sum of the link chances: even splitting the budget cannot improve it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes randomized
choices. The joint design and the comparison with unknown orientation are derived here. -/
theorem capacity (u : ℝ) (pos : 0 < u) (small : u < 1) :
    let B := 1 - u ^ 2; let T := 1 / (1 + u); let G := 5 / 6 - u ^ 2 / (3 * (1 + u) ^ 2)
    let I := Set.Icc (0 : ℝ) 1
    let worst := fun p x => min (served p (B - p) x) (served (B - p) p x)
    0<B ∧ T ∈ I ∧ 1 / 2<T ∧
      (∀ p ∈ Set.Icc 0 B,∀ x ∈ I, served p (B - p) x≤G ∧
        (served p (B - p) x=G ↔ (p=B ∧ x=T) ∨ (p=0 ∧ x=1 - T))) ∧
      ∀ p ∈ Set.Icc 0 B,∀ x ∈ I, worst p x≤served 0 B (1 / 2) ∧
        (worst p x=served 0 B (1 / 2) ↔ x=1 / 2) := by
  intro B T G I worst
  have bp : 0<B := by
    dsimp [B]; nlinarith only [mul_pos (sub_pos.mpr small) (show 0<1 + u by linarith)]
  have den : 0<1 + u := by linarith
  have te : T * (1 + u)=1 := div_mul_cancel₀ _ den.ne'
  have ti : T ∈ I := ⟨div_nonneg zero_le_one den.le, (div_le_iff₀ den).2 (by linarith)⟩
  have th : 1 / 2<T := (lt_div_iff₀ den).2 (by linarith)
  have peak : served B 0 T=G := by dsimp [served, T, B, G]; field_simp; ring
  have opt x (ix : x ∈ I) : served B 0 x≤G ∧ (served B 0 x=G ↔ x=T) := by
    have stat : u ^ 2 * T ^ 2=(1 - T) ^ 2 := by rw [show 1 - T=u * T by linarith only [te]]; ring
    have diff : 3 * (served B 0 T - served B 0 x)=
        (x - T) ^ 2 * (u ^ 2 * (x + 2 * T) + (1 - x) + 2 * (1 - T)) := by
      dsimp [served, B]; nlinarith only [congrArg (fun t : ℝ => 3 * (x - T) * t) stat]
    have coeff : 0<u ^ 2 * (x + 2 * T) + (1 - x) + 2 * (1 - T) := by
      nlinarith only [mul_pos (sq_pos_of_pos pos) (show 0<x + 2 * T by linarith [ix.1]), ix.2, ti.2]
    rw [peak] at diff
    refine ⟨by nlinarith only [diff, mul_nonneg (sq_nonneg (x - T)) coeff.le], ?_, ?_⟩
    · intro e; by_contra ne
      nlinarith only [e, diff, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) coeff]
    · rintro rfl; exact peak
  have symmetry p r x : served p r x=served r p (1 - x) := by dsimp [served]; ring
  have side p (hp : p ∈ Set.Icc 0 B) x (hx : x ∈ I) (high : 1 / 2≤x) :
      served p (B - p) x≤G ∧ (served p (B - p) x=G → x=T ∧ p=B) := by
    have lead : (1 - x) ^ 3≤x ^ 3 := pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith) 3
    have diff : 3 * (served B 0 x - served p (B - p) x)=(B - p) * (x ^ 3 - (1 - x) ^ 3) := by
      dsimp [served]; ring
    have up : served p (B - p) x≤served B 0 x := by
      nlinarith only [diff, mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr lead)]
    refine ⟨up.trans (opt x hx).1, ?_⟩; intro e
    have h := (opt _ hx).2.1 (le_antisymm (opt _ hx).1 (e ▸ up)); subst x
    have strict : (1 - T) ^ 3<T ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr ti.2) (by decide)
    refine ⟨rfl, ?_⟩; by_contra ne
    nlinarith only [diff, peak, e, mul_pos (sub_pos.mpr (lt_of_le_of_ne hp.2 ne))
      (sub_pos.mpr strict)]
  refine ⟨bp, ti, th, ?_, ?_⟩
  · intro p hp x hx; have mirror : served p (B - p) x=served (B - p) (B - (B - p)) (1 - x) := by
      rw [sub_sub_cancel]; exact symmetry ..
    have bound : served p (B - p) x≤G ∧ (served p (B - p) x=G → (p=B ∧ x=T) ∨ (p=0 ∧ x=1 - T)) := by
      rcases le_total (1 / 2) x with right|left
      · have h := side p hp x hx right; exact ⟨h.1, fun e => Or.inl (h.2 e).symm⟩
      · have h := side (B - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩ (1 - x)
          ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
        rw [← mirror] at h; refine ⟨h.1, ?_⟩; intro e; obtain ⟨a, b⟩ := h.2 e
        exact Or.inr ⟨by linarith, by linarith⟩
    refine ⟨bound.1, bound.2, ?_⟩; rintro (⟨r, s⟩|⟨r, s⟩)
    · rw [r, s, sub_self]; exact peak
    · rw [r, s, sub_zero, symmetry, sub_sub_cancel]; exact peak
  · intro p _ x _; have avg : served p (B - p) x + served (B - p) p x=
        2 * served 0 B (1 / 2) - (2 - B) * (x - 1 / 2) ^ 2 := by dsimp [served]; ring
    have cp : 0<2 - B := by dsimp [B]; nlinarith only [sq_nonneg u]
    have l := min_le_left (served p (B - p) x) (served (B - p) p x)
    have r := min_le_right (served p (B - p) x) (served (B - p) p x)
    change worst p x≤_ at l r
    refine ⟨by nlinarith only [l, r, avg, mul_nonneg cp.le (sq_nonneg (x - 1 / 2))], ?_, ?_⟩
    · intro e; by_contra ne
      nlinarith only [l, r, avg, e, mul_pos cp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro rfl; dsimp [worst, served]; rw [min_eq_left (by ring_nf; rfl)]; ring

end MathlibExt.GameTheory.ReciprocalOverflowAllocation
