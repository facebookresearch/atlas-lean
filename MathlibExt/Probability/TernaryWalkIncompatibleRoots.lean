/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Incompatible roots of a ternary walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan gives a forward mixing bound for regular
walks. Existence of a shorter homogeneous step law on a three-cycle is studied here.
-/

@[expose] public section

namespace MathlibExt.Probability.TernaryWalkIncompatibleRoots

/-- **Contrast coordinates after repeated ternary increments.**
For a cyclic increment on three sites with probabilities $a,b,c$ in cyclic order, put
$x=(3a-1)/2$ and $y=(b-c)/2$. The two coordinates after independent increments are
the real part and the coefficient of $i\sqrt{3}$ in $(x+i\sqrt{3}y)^n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan uses transition powers for a regular walk.
These two real coordinates are defined here. -/
def walk (p : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => let q := walk p n
             (q.1 * p.1 - 3 * q.2 * p.2, q.1 * p.2 + q.2 * p.1)

/-- **Homogeneous divisibility of a negative reflection-symmetric contrast.**
An $n$-step root for contrast $-u$ is one fixed ternary increment law whose $n$-fold
walk has coordinates $(-u,0)$. At a proposed step $(x,y)$ the masses are $(1+2x)/3$,
$(1-x)/3+y$, and $(1-x)/3-y$; all three must be nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan states forward estimates for transition
powers. This inverse condition is defined here. -/
def possible (n : ℕ) (u : ℝ) : Prop := ∃ x y : ℝ,
  -1 / 2 ≤ x ∧ 3 * y ≤ 1 - x ∧ -(3 * y) ≤ 1 - x ∧ walk (x, y) n = (-u, 0)


private theorem p3 (x y : ℝ) : walk (x,y) 3 =
    (x*(x^2-9*y^2), 3*y*(x^2-y^2)) := by ext <;> simp [walk] <;> ring

private theorem twice3 (x y : ℝ) : walk (x,y) 6 =
    let a := x*(x^2-9*y^2); let b := 3*y*(x^2-y^2)
    (a^2 - 3*b^2, 2*a*b) := by ext <;> simp [walk] <;> ring

/-- **Six-step ternary roots lie on three lines in contrast coordinates.**
For $t>0$, six equal increments at coordinates $(x,y)$ give contrast $(-t^3,0)$
exactly in these cases: $x=0$ and $3y^2=t$, or $x=3y$ or $x=-3y$ and $12y^2=t$.
This algebraic classification does not impose nonnegativity of the step masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies forward transition powers. The
complete sixth-power fibre is proved here. -/
theorem six_lines {t : ℝ} (ht : 0 < t) (x y : ℝ) : walk (x,y) 6 = (-t^3, 0) ↔
    (x = 0 ∧ 3*y^2 = t) ∨ ((x = 3*y ∨ x = -(3*y)) ∧ 12*y^2 = t) := by
  rw [twice3]; dsimp only
  constructor
  · intro h; have r := congrArg Prod.fst h; have i := congrArg Prod.snd h
    dsimp only at r i
    have ht3 : 0 < t^3 := pow_pos ht _
    have z : x*(x^2-9*y^2) = 0 := by
      rcases mul_eq_zero.mp i with a | b
      · exact (mul_eq_zero.mp a).resolve_left (by norm_num)
      · rw [b] at r; nlinarith [sq_nonneg (x*(x^2-9*y^2))]
    have inj : Function.Injective (fun w : ℝ ↦ w^3) := (show Odd 3 by decide).pow_injective
    rcases mul_eq_zero.mp z with a | a
    · left; refine ⟨a,?_⟩; apply inj; dsimp; rw [a] at r; nlinarith only [r]
    · have product : (x-3*y)*(x+3*y)=0 := by nlinarith only [a]
      have sites : x=3*y ∨ x=-(3*y) := by
        rcases mul_eq_zero.mp product with e | e <;> [left; right] <;> linarith
      right; refine ⟨sites,?_⟩; apply inj; dsimp
      rcases sites with e | e <;> rw [e] at r <;> nlinarith only [r]
  · rintro (⟨rfl,rfl⟩ | ⟨(rfl | rfl),rfl⟩) <;> ext <;> dsimp <;> ring

/-- **Three equal ternary increments need not subdivide into six.**
Fix $0<t≤1/2$. The ternary law with contrast $(-t^3,0)$ has a homogeneous three-step
realization. A homogeneous six-step realization with nonnegative increment masses exists
exactly for $t≤1/3$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan gives contraction estimates for repeated
steps. This incompatibility is proved here. -/
theorem incompatible {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 2) :
    possible 3 (t^3) ∧ (possible 6 (t^3) ↔ t ≤ 1/3) := by
  constructor
  · refine ⟨-t,0,by linarith,by linarith,by linarith,?_⟩; rw [p3]; ext <;> dsimp <;> ring
  · constructor
    · rintro ⟨x,y,a,b,c,h⟩
      rcases (six_lines ht x y).1 h with ⟨e,k⟩ | ⟨(e|e),k⟩
      · nlinarith [mul_nonneg (by linarith : 0 ≤ 1-3*y) (by linarith : 0 ≤ 1+3*y)]
      all_goals nlinarith [mul_nonneg (by linarith : 0 ≤ 1-6*y) (by linarith : 0 ≤ 1+6*y)]
    · intro h; let y := Real.sqrt (t/3)
      have hy : 0 ≤ y := Real.sqrt_nonneg _
      have e : y^2 = t/3 := Real.sq_sqrt (by linarith)
      refine ⟨0,y,by norm_num,by nlinarith,by linarith,?_⟩
      exact (six_lines ht _ _).2 (Or.inl ⟨rfl,by linarith⟩)

end MathlibExt.Probability.TernaryWalkIncompatibleRoots
