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
# Distinguishing scheduling from local holding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, independent product walks, pp. 106–107; §2.4.2, walk transitions, pp. 35–37. Vadhan
describes simultaneous independent walks in the graph tensor product. The asynchronous scheduler
with state-specific holding and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AsynchronousCoordinateClockFibers
variable {I J : Type*}

/-- **Clock equations for one-coordinate scheduling.** The reciprocals $x_i,y_j$
of the two local move probabilities must be at least one. The scheduler's two probabilities
are then the observed directional move masses multiplied by these respective reciprocals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, independent product walks, pp. 106–107; §2.4.2, walk transitions, pp. 35–37. Vadhan
describes graph products in which both coordinates move. This asynchronous clock model is defined
here. -/
def clocks (h v : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :=
  (∀ i,1≤x i) ∧ (∀ j,1≤y j) ∧ ∀ i j,h i j*x i+v i j*y j=1

/-- **All local clocks compatible with an asynchronous movement table.** Given
positive directional movement rates at all state pairs, take any compatible reference pair
of reciprocal local move rates and fix one row and column. Every other pair is specified by
one real displacement of the reference row clock. Its allowable values obey the displayed
bounds for all rows and columns. A nonzero displacement is possible only when every cross
rectangle of horizontal-to-vertical odds has zero determinant. In that separable case every
displacement meeting the bounds works, with scheduler probabilities then fixed at each pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, independent product walks, pp. 106–107; §2.4.2, walk transitions, pp. 35–37. Vadhan
describes independent coordinate transitions for tensor walks. The one-coordinate scheduler and
the full parameterization of its clock ambiguity are proved here. -/
theorem classify (h v : I → J → ℝ) (ph : ∀ i j, 0 < h i j) (pv : ∀ i j, 0 < v i j)
    (x : I → ℝ) (y : J → ℝ) (ref : clocks h v x y) (a : I) (b : J) :
    let o := fun i j ↦ h i j/v i j; let u := fun i ↦ o a b/o i b
    let flat := ∀ i j,o i j*o a b=o i b*o a j
    let good := fun t : ℝ ↦ (∀ i,(1-x i)/u i≤t) ∧ (∀ j,t≤(y j-1)/o a j) ∧ (t=0 ∨ flat)
    (∀ X Y,clocks h v X Y ↔ ∃ t,good t ∧ X=(fun i ↦ x i+t*u i) ∧ Y=(fun j ↦ y j-t*o a j)) ∧
      (∀ X Y,clocks h v X Y → ¬flat → X=x ∧ Y=y) ∧
      ∀ X Y,clocks h v X Y → ∀ i j,h i j*X i∈Set.Icc (0:ℝ) 1 ∧ v i j*Y j=1-h i j*X i := by
  intro o u flat good; have op i j : 0 < o i j := div_pos (ph i j) (pv i j)
  have up i : 0 < u i := div_pos (op a b) (op i b)
  have fac i j : o i j*v i j=h i j := div_mul_cancel₀ _ (pv i j).ne'
  have mult i : u i*o i b=o a b := div_mul_cancel₀ _ (op i b).ne'
  have eq (X Y) : clocks h v X Y ↔ ∃ t,good t ∧ X=(fun i ↦ x i+t*u i) ∧
      Y=(fun j ↦ y j-t*o a j) := by
    constructor
    · intro fits; let t := X a-x a
      have balance i j : o i j*(X i-x i)=y j-Y j := by
        apply mul_right_cancel₀ (pv i j).ne'
        linear_combination fits.2.2 i j-ref.2.2 i j + (X i-x i)*fac i j
      have yEq j : Y j=y j-t*o a j := by have e := balance a j; dsimp [t]; linarith
      have xEq i : X i=x i+t*u i := by
        apply mul_right_cancel₀ (op i b).ne'
        linear_combination balance i b - balance a b - t*mult i
      refine ⟨t,⟨?_,?_,?_⟩,funext xEq,funext yEq⟩
      · intro i; apply (div_le_iff₀ (up i)).mpr; linarith only [xEq i,fits.1 i]
      · intro j; apply (le_div_iff₀ (op a j)).mpr; linarith only [yEq j,fits.2.1 j]
      · by_cases z : t=0; · exact Or.inl z
        right; intro i j; have e := balance i j; rw [xEq i,yEq j] at e
        have m : t*(o i j*u i-o a j)=0 := by linarith only [e]
        have cross := (mul_eq_zero.mp m).resolve_left z
        linear_combination o i b*cross - o i j*mult i
    · rintro ⟨t,⟨lo,hi,cond⟩,rfl,rfl⟩
      refine ⟨fun i ↦ by dsimp; linarith only [(div_le_iff₀ (up i)).mp (lo i)],
        fun j ↦ by dsimp; linarith only [(le_div_iff₀ (op a j)).mp (hi j)],?_⟩
      intro i j; rcases cond with rfl|fl; · simpa using ref.2.2 i j
      have e : o i j*u i=o a j := by
        apply mul_right_cancel₀ (op i b).ne'; linear_combination fl i j + o i j*mult i
      linear_combination ref.2.2 i j + t*v i j*e - t*u i*fac i j
  refine ⟨eq,?_,?_⟩
  · intro X Y ok ne; obtain ⟨t,⟨_,_,c⟩,rfl,rfl⟩ := (eq _ _).mp ok
    rcases c with rfl|bad; · simp
    exact (ne bad).elim
  · intro X Y ok i j; have e := ok.2.2 i j; have px : 0≤X i := zero_le_one.trans (ok.1 i)
    have py : 0≤Y j := zero_le_one.trans (ok.2.1 j)
    exact ⟨⟨mul_nonneg (ph i j).le px,by linarith only [e,mul_nonneg (pv i j).le py]⟩,
      by linarith only [e]⟩

end MathlibExt.Probability.AsynchronousCoordinateClockFibers
