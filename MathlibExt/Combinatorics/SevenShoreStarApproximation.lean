/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Uniform seven-shore approximation of a weighted cut

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines cuts through crossing edges. The minimax
visible-edge approximation on the seven unoriented nontrivial shores is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SevenShoreStarApproximation

/-- **The seven unoriented nontrivial cut weights on four visible terminals.**
List edges in order $01,02,03,12,13,23$. The first four outputs isolate the four
individual terminals. The last three cut the pairs containing terminal zero from
their complements. No constant baseline is added.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines cut size by the crossing edges. This list of the
visible-edge predictions for seven terminal observations is defined here. -/
def shores (x : Fin 6 → ℝ) : Fin 7 → ℝ := ![x 0+x 1+x 2,x 0+x 3+x 4,x 1+x 3+x 5,
  x 2+x 4+x 5,x 1+x 2+x 3+x 4,x 0+x 2+x 3+x 5,x 0+x 1+x 4+x 5]

/-- **A nonnegative visible graph attains the exact uniform error of an unequal hidden star.**
The four positive incident weights are strictly increasing, and the largest is less
than the sum of the others. On each shore minimize over both positions of the hidden
center. Seek one visible graph fitting all seven terminal cuts without an offset.
Its least worst absolute error is one seventh the smaller of twice the lightest
spoke and the excess of the other three over the largest. Even allowing signed
edges cannot lower this error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan studies graph cuts. The sharp seven-shore approximation
error and its nonnegative attaining edge table are proved here. -/
theorem minimax (a b c d : ℝ) (order : 0 < a ∧ a < b ∧ b < c ∧ c < d) (spread : d < a + b + c) :
    let t := min (a+d) (b+c); let target : Fin 7 → ℝ := ![a,b,c,d,a+b,a+c,t]
    let e := min (2*a) (a+b+c-d)/7
    let fits := fun (x : Fin 6 → ℝ) E ↦ ∀ j,|shores x j-target j|≤E
    (∃ x,(∀ i,0≤x i) ∧ fits x e) ∧ ∀ x E,fits x E → e≤E := by
  intro t target e fits; obtain ⟨pa,ab,bc,cd⟩ := order
  have pe : 0≤e := by dsimp [e]; exact div_nonneg (le_min (by linarith) (by linarith)) (by norm_num)
  have bal : 7*e=a+t-d := by dsimp only [e,t]; simp only [min_def]; split_ifs <;> linarith
  constructor
  · let x : Fin 6 → ℝ := ![3*e/2,3*e/2,(a+d-t+3*e)/2,(b+c-t+3*e)/2,
      (b+d-(a+c)+3*e)/2,(c+d-(a+b)+3*e)/2]
    refine ⟨x,?_,?_⟩
    · have l : t≤a+d := min_le_left _ _; have h : t≤b+c := min_le_right _ _
      intro i; fin_cases i <;> dsimp [x] <;> linarith
    · intro j; rw [abs_le]
      fin_cases j <;> dsimp [shores,x,target] <;> constructor <;> linarith only [bal,pe]
  · intro x E ok; have h j := abs_le.mp (ok j)
    have a := (h 0).2; have b := (h 1).2; have c := (h 2).2; have d := (h 3).2
    have f := (h 4).1; have g := (h 5).1; have k := (h 6).1
    dsimp [shores,target] at a b c d f g k; linarith only [a,b,c,d,f,g,k,bal]

end MathlibExt.Combinatorics.SevenShoreStarApproximation
