/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# One terminal reset at two walk lags

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, p. 36. Vadhan evolves a walk by a transition matrix. The single
terminal-reset experiment and its kernel/reset-law ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneResetLagPairFibers
open Finset

/-- **One terminal reset after one or two ordinary steps.**
On a finite state set, keep the endpoint with probability $t$, otherwise replace it by an
independent draw of law $v$. The second entry uses one terminal reset, not a reset after each of
its two steps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, p. 36. Vadhan describes transitions using a random-walk matrix. The
two-lag single-reset experiment is defined here. -/
def tables {I : Type*} [Fintype I] (P : I → I → ℝ) (t : ℝ) (v : I → ℝ) (i j : I) :=
  (t*P i j+(1-t)*v j,t*(∑ k,P i k*P k j)+(1-t)*v j)

private theorem compose {I : Type*} [Fintype I] (P : I → I → ℝ) (t : ℝ) (v : I → ℝ)
    (row : ∀ i, (∑ k, P i k) = 1) (i j : I) :
    let M := fun i j ↦ (tables P t v i j).1
    (∑ k,M i k*M k j)=t*(tables P t v i j).2+(1-t)*(∑ k,v k*M k j) := by
  intro M; have split k : M i k*M k j=t^2*(P i k*P k j)+P i k*(t*(1-t)*v j)+
      (1-t)*(v k*M k j) := by dsimp only [M,tables]; ring
  simp only [split,sum_add_distrib,←mul_sum,←sum_mul,row,one_mul]; dsimp only [tables]; ring

/-- **Row contrast identifies the live rate; the first table determines the remaining fiber.**
On a finite state set, two row-stochastic candidates have interior live rates. Suppose the
reference second table has different values in one column in two rows. Equal reports at both
lags are equivalent to equal rates, the displayed compensating change in each kernel entry, and
equal reset laws *after* transport through the observed first table. A three-state example has
positive ordinary transitions and visible second lag contrast, yet admits two different reset
laws and kernels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, p. 36. Vadhan evolves a walk by its transition matrix. The exact
ambiguity under a terminal reset, including the positive example, is derived here. -/
theorem fiber {I : Type*} [Fintype I] (P Q : I → I → ℝ) (v w : I → ℝ) (t s : ℝ)
    (rates : t ∈ Set.Ioo (0 : ℝ) 1 ∧ s ∈ Set.Ioo (0 : ℝ) 1) (a b c : I)
    (rp : ∀ i, (∑ k, P i k) = 1) (rq : ∀ i, (∑ k, Q i k) = 1)
    (contrast : (tables P t v a c).2 ≠ (tables P t v b c).2) :
    (let M := fun i j ↦ (tables P t v i j).1
     (∀ i j,tables P t v i j=tables Q s w i j) ↔ t=s ∧
       (∀ i j,t*(Q i j-P i j)=(1-t)*(v j-w j)) ∧ ∀ j,(∑ k,v k*M k j)=∑ k,w k*M k j) ∧
      (let u : Fin 3 → ℝ := ![3/8,1/8,1/2]; let z : Fin 3 → ℝ := ![1/8,3/8,1/2]
       let M := fun i j : Fin 3 ↦ if i=2 then (if j=2 then (3/5:ℝ) else 1/5)
         else (if j=2 then (1/5:ℝ) else 2/5)
       let K := fun (v : Fin 3 → ℝ) i j ↦ (4*M i j-v j)/3
       u≠z ∧ K u≠K z ∧ (∀ i j,0<K u i j ∧ 0<K z i j) ∧
         (tables (K u) (3/4) u 0 2).2≠(tables (K u) (3/4) u 2 2).2 ∧
         ∀ i j,tables (K u) (3/4) u i j=tables (K z) (3/4) z i j) := by
  classical
  constructor
  · intro M; constructor
    · intro obs
      have fst i j := congrArg Prod.fst (obs i j); have snd i j := congrArg Prod.snd (obs i j)
      have relation i j : t*(tables P t v i j).2+(1-t)*(∑ k,v k*M k j)=
          s*(tables P t v i j).2+(1-s)*(∑ k,w k*M k j) := by
        rw [←compose P t v rp]; dsimp only [M]; simp only [fst,snd]; exact compose Q s w rq i j
      have prod : (t-s)*((tables P t v a c).2-(tables P t v b c).2)=0 := by
        linear_combination relation a c-relation b c
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr contrast))
      subst s; refine ⟨rfl,?_,?_⟩
      · intro i j; have e := fst i j; dsimp only [tables] at e; linear_combination -e
      · intro j; apply mul_left_cancel₀ (sub_ne_zero.mpr rates.1.2.ne')
        linear_combination relation a j
    · rintro ⟨rfl,move,law⟩
      have fst i j : (tables P t v i j).1=(tables Q t w i j).1 := by
        dsimp only [tables]; linear_combination -(move i j)
      intro i j; apply Prod.ext (fst i j)
      have e := compose P t v rp i j; have g := compose Q t w rq i j
      dsimp only at e g; simp only [←fst] at g; change (∑ k,M i k*M k j)=_ at e g
      change (∑ k,M i k*M k j)=t*_+(1-t)*(∑ k,v k*M k j) at e; rw [law] at e
      apply mul_left_cancel₀ rates.1.1.ne'; linear_combination g-e
  · intro u z M K; refine ⟨?_,?_,?_,?_,?_⟩
    · intro e; have h := congrFun e 0; norm_num [u,z] at h
    · intro e; have h := congrFun (congrFun e 0) 0; norm_num [K,M,u,z] at h
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [K,M,u,z]
    · norm_num [tables,K,M,u,Fin.sum_univ_succ]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [tables,K,M,u,z,Fin.sum_univ_succ]

end MathlibExt.Probability.OneResetLagPairFibers
