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
# Pair and triple collision losses under label mixing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash collisions, pp. 66–67; §6.4, collision probabilities, p. 204. Vadhan uses collision
probabilities to compare hash outputs. The paired mixing interventions and recovery from the two
collision orders are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairMixingCollisionMomentInverse

/-- **Loss of two- and three-copy collision masses under a random label exchange.**
At two distinct labels with masses $x,y$ apply their transposition with probability $t$
independently on every new draw. Other masses do not change. The loss is the original
sum of second or third powers minus its value after the two masses are mixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash collisions, pp. 66–67; §6.4, collision probabilities, p. 204. Vadhan uses collision
probabilities in hashing. This two-order response to a private random transposition is defined
here. -/
def loss (x y t : ℝ) := let u := (1-t)*x+t*y; let v := (1-t)*y+t*x
  (x^2+y^2-u^2-v^2,x^3+y^3-u^3-v^3)

/-- **Pair and triple collision losses identify the masses and the swap rate up to complement.**
Compare all named pair exchanges under an interior common rate in the reference model.
The comparison rate is not restricted in advance.
With three named pairwise distinct reference levels the observations force all masses to
agree and the rates to agree or be complementary. No positivity or normalization of the
mass tables is needed algebraically. For just two levels there are even normalized
positive binary laws with different masses and noncomplementary rates producing the same
two losses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash collisions, pp. 66–67; §6.4, collision probabilities, p. 204. Vadhan studies the
collision probability of hash outputs. The joint swap-loss inverse and the two-level
counterexample are proved here. -/
theorem identify {I : Type*} (x y : I → ℝ) (t u : ℝ) (a b c : I)
    (pt : 0 < t ∧ t < 1)
    (ab : x a ≠ x b) (ac : x a ≠ x c) (bc : x b ≠ x c) :
    ((∀ i j,loss (x i) (x j) t=loss (y i) (y j) u) ↔ x=y ∧ (t=u ∨ t=1-u)) ∧
      loss (7/10) (3/10) (1/2)=loss (3/4) (1/4) (1/5) := by
  have calcLoss (p q r : ℝ) : loss p q r=
      (2*r*(1-r)*(p-q)^2,3*r*(1-r)*(p-q)^2*(p+q)) := by unfold loss; ring
  refine ⟨?_,by norm_num [loss]⟩; constructor
  · intro fit; have sums i j (ne : x i≠x j) : x i+x j=y i+y j := by
      have h := fit i j; simp only [calcLoss,Prod.mk.injEq] at h
      have pos : 0 < t*(1-t)*(x i-x j)^2 := mul_pos (mul_pos pt.1 (sub_pos.mpr pt.2))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
      apply mul_left_cancel₀ pos.ne'; linear_combination h.2/3-(y i+y j)*h.1/2
    have A := sums a b ab; have B := sums a c ac; have C := sums b c bc
    have first : x a=y a := by linarith only [A,B,C]
    have second : x b=y b := by linarith only [A,B,C]
    have eq : x=y := by
      funext i; by_cases e : x i=x a
      · have h := sums i b (e ▸ ab); linarith only [h,second]
      · have h := sums i a e; linarith only [h,first]
    subst y; have h := congrArg Prod.fst (fit a b); rw [calcLoss,calcLoss] at h
    have z : (t-u)*(t-(1-u))=0 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ab)); linear_combination -h/2
    exact ⟨rfl,(mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp⟩
  · rintro ⟨rfl,e|e⟩ i j
    · rw [e]
    · rw [e,calcLoss,calcLoss]; congr 1 <;> ring

end MathlibExt.Probability.PairMixingCollisionMomentInverse
