/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sparse return observations on a ternary ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walk transitions. The return-only alias
classification and its interior admissibility criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SparseTernaryReturnAliases

/-- **Home probabilities at two, three and four steps on a ternary ring.** Each step
independently stays, moves clockwise or moves counterclockwise with masses $a,b,c$.
Only endpoints equal to the start are registered. No one-step reading is included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes graph walk transitions. These
multinomial return readings for the three-site ring are defined here. -/
def returns (a b c : ℝ) :=
  (a^2+2*b*c,a^3+b^3+c^3+6*a*b*c,a^4+12*a^2*b*c+4*a*b^3+4*a*c^3+6*b^2*c^2)

/-- **The only extra return alias complements all three masses about one third.**
Write the stay mass as $(1+2x)/3$ and the two directed masses as $(1-x)/3\pm y$.
Reflection negates $y$. The three recorded return probabilities fix $y$ up to sign;
they also fix $x$ except that $x$ can change sign when $x^2=9y^2$. For an interior
law there is a distinct compatible stay mass exactly when $x$ is nonzero, the ray
condition holds, and every original mass is strictly below two thirds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents walks by one-step transitions. The
off-axis alias and its precise positivity test from three delayed return measurements are derived
here. -/
theorem classify (x y X Y : ℝ) :
    let a := fun u : ℝ ↦ (1+2*u)/3; let b := fun u v : ℝ ↦ (1-u)/3+v
    let hit := fun u v ↦ returns (a u) (b u v) (b u (-v))
    let good := fun u v ↦ 0<a u ∧ 0<b u v ∧ 0<b u (-v)
    (hit x y=hit X Y ↔ (Y=y ∨ Y= -y) ∧ (X=x ∨ (X= -x ∧ x^2=9*y^2))) ∧
      ((∃ u v,good u v ∧ u≠x ∧ hit x y=hit u v) ↔
        x≠0 ∧ x^2=9*y^2 ∧ a x<2/3 ∧ b x y<2/3 ∧ b x (-y)<2/3) := by
  intro a b hit good
  have main (X Y : ℝ) : hit x y=hit X Y ↔
      (Y=y ∨ Y= -y) ∧ (X=x ∨ (X= -x ∧ x^2=9*y^2)) := by
    constructor
    · intro eq; simp only [hit,returns,a,b,Prod.mk.injEq] at eq
      obtain ⟨r,s,t⟩ := eq
      have d : x^2-3*y^2=X^2-3*Y^2 := by linear_combination 3*r/2
      have p : x^2*y^2=X^2*Y^2 := by
        linear_combination ((x^2-3*y^2+X^2-3*Y^2)*d-3*t/2)/12
      have e : (x^2+3*y^2)^2=(X^2+3*Y^2)^2 := by
        linear_combination (x^2-3*y^2+X^2-3*Y^2)*d+12*p
      have sum : x^2+3*y^2=X^2+3*Y^2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
        · exact h
        · nlinarith only [h,sq_nonneg x,sq_nonneg X,sq_nonneg y,sq_nonneg Y]
      have ey := sq_eq_sq_iff_eq_or_eq_neg.mp (show Y^2=y^2 by linarith only [sum,d])
      have ex := sq_eq_sq_iff_eq_or_eq_neg.mp (show X^2=x^2 by linarith only [sum,d])
      refine ⟨ey,?_⟩; rcases ex with e|e
      · exact .inl e
      · by_cases z : x=0
        · left; simp [e,z]
        · right; refine ⟨e,?_⟩; apply mul_left_cancel₀ z; subst X
          rcases ey with rfl|rfl <;> linear_combination 3*s/4
    · rintro ⟨h,k⟩; rcases h with rfl|rfl <;> rcases k with rfl|⟨rfl,z⟩ <;>
        simp only [hit,returns,a,b,Prod.mk.injEq] <;> refine ⟨?_,?_,?_⟩ <;>
        first | ring_nf; done | linear_combination 4*x*z/3
  refine ⟨main X Y,?_⟩; constructor
  · rintro ⟨u,v,ok,ne,h⟩; obtain ⟨vEq,eq|⟨rfl,ray⟩⟩ := (main u v).mp h
    · contradiction
    · refine ⟨by intro z; simp [z] at ne,ray,?_⟩; rcases vEq with rfl|rfl <;>
        dsimp [good,a,b] at ok ⊢ <;> obtain ⟨i,j,k⟩ := ok <;> refine ⟨?_,?_,?_⟩ <;> linarith
  · rintro ⟨nz,ray,i,j,k⟩
    refine ⟨-x,y,?_,by intro e; apply nz; linarith,(main _ _).mpr ⟨.inl rfl,.inr ⟨rfl,ray⟩⟩⟩
    dsimp [a,b,good] at *; constructor <;> first | linarith | constructor <;> linarith

end MathlibExt.Probability.SparseTernaryReturnAliases
