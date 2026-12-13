/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Reporting two forecasts when the better score may be highlighted -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedEventHighlight

/-- **Expected grading loss on two different binary questions.** Both events are
fair, with equal outcomes of total probability $t$ and different outcomes of total
probability $1-t$. Reports $x,y$ concern the first and second question respectively.
With probability $p$ only the smaller realized squared error counts; otherwise the
two errors are averaged. The grading coin is independent of both outcomes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
choices. The two questions and score lottery are specified here. -/
def loss (p t x y : ℝ) :=
  let grade := fun a b : ℝ => p * min a b + (1 - p) * (a + b) / 2
  t * (grade (x ^ 2) (y ^ 2) + grade ((1 - x) ^ 2) ((1 - y) ^ 2)) / 2+
    (1 - t) * (grade (x ^ 2) ((1 - y) ^ 2) + grade ((1 - x) ^ 2) (y ^ 2)) / 2

/-- **Highlighting changes optimal reports even when the two questions are independent.**
Assume an interior agreement rate $t$ and a positive highlighting probability $p$
below one. Put $a=(1-p)/2$ and $b=a+pt$. The minimizing reports are $(a,b)$ and
its swaps and simultaneous complements, with no other optima. Under ordinary mean
grading their excess loss over two honest halves is $p²(1/4+(t-1/2)²)/2$. Thus
this excess distinguishes agreement rates only up to complementation for fixed $p$;
it remains strictly positive even at the independence point.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the comparison
of possible actions. The grading distortion and its ambiguity are derived here. -/
theorem reports (p t : ℝ) (mix : p ∈ Set.Ioo 0 1) (rate : t ∈ Set.Ioo 0 1) :
    let I := Set.Icc (0 : ℝ) 1; let a := (1 - p) / 2; let b := a + p * t
    let excess := fun s : ℝ => p ^ 2 * (1 / 4 + (s - 1 / 2) ^ 2) / 2
    a ∈ I ∧ b ∈ I ∧ (∀ x ∈ I,∀ y ∈ I, loss p t a b≤loss p t x y ∧
      (loss p t x y=loss p t a b ↔ (x=a ∧ y=b) ∨ (x=b ∧ y=a) ∨
        (x=1 - a ∧ y=1 - b) ∨ (x=1 - b ∧ y=1 - a))) ∧
      loss 0 t a b - loss 0 t (1 / 2) (1 / 2)=excess t ∧ 0<excess t ∧
      ∀ s : ℝ, excess s=excess t ↔ s=t ∨ s=1 - t := by
  intro I a b excess
  have swap x y : loss p t x y=loss p t y x := by
    dsimp [loss]; rw [min_comm (x ^ 2) (y ^ 2), min_comm ((1 - x) ^ 2) ((1 - y) ^ 2),
      min_comm (x ^ 2) ((1 - y) ^ 2), min_comm ((1 - x) ^ 2) (y ^ 2)]; ring
  have flip x y : loss p t (1 - x) (1 - y)=loss p t x y := by
    dsimp [loss]; simp only [sub_sub_cancel]; ring
  have interval z (h : z ∈ I) : 1 - z ∈ I := ⟨by linarith [h.2], by linarith [h.1]⟩
  have wedge x y (ix : x ∈ I) (iy : y ∈ I) (le : x≤y) (s : x + y≤1) :
      loss p t x y=(x ^ 2 + y ^ 2) / 2 - a * x - b * y + (1 - p) / 2 + p * t / 2 := by
    have sq (u v : ℝ) (nn : 0≤u) (uv : u≤v) : u ^ 2≤v ^ 2 := by
      nlinarith only [mul_self_le_mul_self nn uv]
    dsimp [loss]; rw [min_eq_left (sq _ _ ix.1 le),
      min_eq_right (sq _ _ (sub_nonneg.mpr iy.2) (by linarith)),
      min_eq_left (sq _ _ ix.1 (by linarith)), min_eq_right (sq _ _ iy.1 (by linarith))]
    dsimp [a, b]; ring
  have ap : 0≤a := by dsimp [a]; linarith [mix.2]
  have ab : a≤b := by dsimp [b]; nlinarith only [mul_nonneg mix.1.le rate.1.le]
  have sum : a + b≤1 := by
    dsimp [b, a]; nlinarith only [mul_le_mul_of_nonneg_left rate.2.le mix.1.le]
  have ia : a ∈ I := ⟨ap, by linarith⟩; have ib : b ∈ I := ⟨ap.trans ab, by linarith⟩
  have best x y (ix : x ∈ I) (iy : y ∈ I) (xy : x≤y) (small : x + y≤1) :
      loss p t a b≤loss p t x y ∧ (loss p t x y=loss p t a b → x=a ∧ y=b) := by
    rw [wedge x y ix iy xy small, wedge a b ia ib ab sum]; constructor
    · nlinarith only [sq_nonneg (x - a), sq_nonneg (y - b)]
    · intro hit; constructor <;> by_contra ne <;> nlinarith only [hit, sq_nonneg (x - a),
        sq_nonneg (y - b), sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  let orbit := fun x y : ℝ => (x=a ∧ y=b) ∨ (x=b ∧ y=a) ∨
    (x=1 - a ∧ y=1 - b) ∨ (x=1 - b ∧ y=1 - a)
  have ord x y (ix : x ∈ I) (iy : y ∈ I) (xy : x≤y) : loss p t a b≤loss p t x y ∧
      (loss p t x y=loss p t a b → orbit x y) := by
    by_cases s : x + y≤1
    · obtain ⟨lo, eq⟩ := best _ _ ix iy xy s; exact ⟨lo, fun e => Or.inl (eq e)⟩
    · obtain ⟨lo, eq⟩ := best (1 - y) (1 - x) (interval _ iy) (interval _ ix)
        (by linarith) (by linarith)
      rw [flip, swap y x] at lo eq; refine ⟨lo, ?_⟩; intro e; obtain ⟨u, v⟩ := eq e
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  refine ⟨ia, ib, ?_, ?_, ?_, ?_⟩
  · intro x ix y iy; change _ ∧ (_ ↔ orbit x y)
    have res : loss p t a b≤loss p t x y ∧ (loss p t x y=loss p t a b → orbit x y) := by
      rcases le_total x y with l|r
      · exact ord x y ix iy l
      · obtain ⟨lo, eq⟩ := ord y x iy ix r; rw [swap y x] at lo eq
        refine ⟨lo, ?_⟩; intro e; have := eq e; dsimp [orbit] at *; tauto
    refine ⟨res.1, res.2, ?_⟩
    rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩)
    · rfl
    · exact swap ..
    · exact flip ..
    · rw [flip, swap]
  · simp only [loss, zero_mul, sub_zero, zero_add, one_mul]; dsimp [excess, b, a]; ring
  · have pp := mix.1; dsimp [excess]; positivity
  · intro s; dsimp [excess]; constructor
    · intro h; have z : (s - t) * (s + t - 1)=0 := by
        apply mul_left_cancel₀ (sq_pos_of_pos mix.1).ne'; nlinarith only [h]
      rcases mul_eq_zero.mp z with e|e
      · left; linarith only [e]
      · right; linarith only [e]
    · rintro (rfl|e)
      · rfl
      · rw [e]; ring

end MathlibExt.GameTheory.PairedEventHighlight
