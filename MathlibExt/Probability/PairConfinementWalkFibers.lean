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
# Identification from pair confinement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random-walk transitions, p. 36. Vadhan describes transitions of a directed walk. The
region-specific confinement measurements and their complete ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairConfinementWalkFibers

/-- **Survival from the two starts in a monitored pair.** For transition weights $P$,
iterate the restriction to the ordered sites $i,j$, starting from a column of ones.
For distinct sites of a substochastic kernel the entries are the chances of staying
inside the pair through the specified number of transitions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random-walk transitions, p. 36. Vadhan gives walk evolution by transition weights. The
monitored two-site survival table is defined here. -/
def live {I : Type*} (P : I → I → ℝ) (i j : I) : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | n+1 => let (x,y) := live P i j n; (P i i*x+P i j*y,P j i*x+P j j*y)

/-- **Two confinement horizons classify observations at every later time.** On any
menu of ordered pairs, the two within-pair row sums must agree across candidates.
At pairs where those two sums differ, both diagonal entries must also agree. These
conditions are necessary already at horizons one and two and sufficient for all
horizons. No information about transitions outside the monitored pairs is required.
For signed transition tables the same algebraic equivalence holds without normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random-walk transitions, p. 36. Vadhan describes the transition rule for a finite walk.
The pair-confinement equivalence and exceptional equal-survival case are derived here. -/
theorem fibers {I : Type*} (P Q : I → I → ℝ) (menu : I → I → Prop) :
    let row := fun (R : I → I → ℝ) i j ↦ R i i+R i j
    let short := ∀ i j,menu i j → live P i j 1=live Q i j 1 ∧ live P i j 2=live Q i j 2
    let params := ∀ i j,menu i j → row P i j=row Q i j ∧ row P j i=row Q j i ∧
      (row P i j≠row P j i → P i i=Q i i ∧ P j j=Q j j)
    (short ↔ params) ∧ (short ↔ ∀ i j,menu i j → ∀ n,live P i j n=live Q i j n) := by
  intro row short params
  have parse (R : I → I → ℝ) i j : live R i j 1=(row R i j,row R j i) := by
    simp [live,row,add_comm]
  have forward : short → params := by
    intro h i j m; obtain ⟨one,two⟩ := h i j m; rw [parse,parse,Prod.mk.injEq] at one
    have u := one.1; have v := one.2; refine ⟨u,v,?_⟩; intro ne
    have second (R : I → I → ℝ) : live R i j 2=
        (R i i*row R i j+R i j*row R j i,R j i*row R i j+R j j*row R j i) := by
      rw [live,parse]
    rw [second,second,← u,← v] at two
    constructor
    · have x := congrArg Prod.fst two
      dsimp only at x
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne); dsimp only [row] at *
      linear_combination x-(P j j+P j i)*u
    · have y := congrArg Prod.snd two
      dsimp only at y
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne.symm); dsimp only [row] at *
      linear_combination y-(P i i+P i j)*v
  have all : params → ∀ i j,menu i j → ∀ n,live P i j n=live Q i j n := by
    intro h i j m; obtain ⟨u,v,test⟩ := h i j m; by_cases eq : row P i j=row P j i
    · have balanced (R : I → I → ℝ) (x : ℝ) (f : row R i j=x) (g : row R j i=x) n :
          live R i j n=(x^n,x^n) := by
        induction n with
        | zero => simp [live]
        | succ n ih => rw [live,ih]; dsimp only; rw [← add_mul,← add_mul]
                       dsimp only [row] at f g; rw [f,add_comm (R j i),g,pow_succ,mul_comm]
      intro n; rw [balanced P _ rfl eq.symm,balanced Q _ u.symm (v.symm.trans eq.symm)]
    · obtain ⟨a,b⟩ := test eq; dsimp only [row] at u v
      have c : P i j=Q i j := by linarith
      have d : P j i=Q j i := by linarith
      intro n; induction n with | zero => rfl | succ n ih => rw [live,ih,live,a,b,c,d]
  have truncate (h : ∀ i j,menu i j → ∀ n,live P i j n=live Q i j n) : short :=
    fun i j m ↦ ⟨h i j m 1,h i j m 2⟩
  exact ⟨⟨forward,fun h ↦ truncate (all h)⟩,⟨fun h ↦ all (forward h),truncate⟩⟩

end MathlibExt.Probability.PairConfinementWalkFibers
