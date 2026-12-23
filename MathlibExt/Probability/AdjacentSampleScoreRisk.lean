/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A moment recursion for sums of adjacent-pair scores

For weights `p` on a finite type and a score `g` on pairs, `moments` is a first-step recursion for
a pair of real numbers, and `risk` computes their `p`-averages when `p` is nonnegative with total
one. The module defines no random sequence, law or expectation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, pp. 68–69. Vadhan considers
sampling averages and their second moments. The adjacent-pair identity and zero-growth criterion
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AdjacentSampleScoreRisk
open Finset
variable {I : Type*} [Fintype I]

/-- **A first-step recursion for adjacent-pair scores.** `moments p g 0 i` is `(0, 0)`. For
`n + 1`, with `(m₁ j, m₂ j) = moments p g n j`, the first component is
$\sum_j p_j\,(g(i,j)+m_1(j))$ and the second is $\sum_j p_j\,(g(i,j)^2+2g(i,j)\,m_1(j)+m_2(j))$.
No hypothesis on the weights $p$ is needed for the definition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, pp. 68–69. Vadhan studies
sample averages and second moments. This recursion is defined here. -/
noncomputable def moments (p : I → ℝ) (g : I → I → ℝ) : ℕ → I → ℝ × ℝ
  | 0,_ => (0,0)
  | n+1,i => (∑ j,p j*(g i j+(moments p g n j).1),
    ∑ j,p j*((g i j)^2+2*g i j*(moments p g n j).1+(moments p g n j).2))

/-- **Averages of the moment recursion and its zero-growth case.** Let $p$ be nonnegative
weights with total one, write $E f=\sum_i p_i f(i)$ and $r(i)=E\,g(i,\cdot)$, and assume
$E\,r=0$. Put $e=E_iE_j\,g(i,j)^2$, $c=E_iE_j\,g(i,j)\,r(j)$ and $D=e+2c$. For every $n$, the
$p$-averages of the two components of `moments p g (n+1)` are $0$ and $e+nD$. Moreover $D\ge0$,
and $D=0$ exactly when $g(i,j)=r(i)-r(j)$ for all $i,j$ of positive weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, pp. 68–69. Vadhan gives
second-moment calculations for sampling. These overlapping-pair identities are proved here. -/
theorem risk (p : I → ℝ) (g : I → I → ℝ) (nn : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1) :
    let E := fun f : I → ℝ ↦ ∑ i,p i*f i; let row := fun i ↦ E (g i)
    E row=0 → let e := E fun i ↦ E fun j ↦ (g i j)^2
    let c := E fun i ↦ E fun j ↦ g i j*row j
    let D := e+2*c
    (∀ n,E (fun i ↦ (moments p g (n+1) i).1)=0 ∧ E (fun i ↦ (moments p g (n+1) i).2)=e+n*D) ∧
      0 ≤ D ∧ (D=0 ↔ ∀ i j,0<p i → 0<p j → g i j=row i-row j) := by
  classical
  intro E row center e c D
  have add (f h : I → ℝ) : E (fun i ↦ f i+h i)=E f+E h := by
    dsimp [E]; simp_rw [mul_add,sum_add_distrib]
  have sub (f h : I → ℝ) : E (fun i ↦ f i-h i)=E f-E h := by
    dsimp [E]; simp_rw [mul_sub,sum_sub_distrib]
  have scale (a : ℝ) (f : I → ℝ) : E (fun i ↦ a*f i)=a*E f := by
    dsimp [E]; simp_rw [mul_left_comm (p _) a _,← mul_sum]
  have const (a : ℝ) : E (fun _ ↦ a)=a := by dsimp [E]; rw [← sum_mul,norm,one_mul]
  have first n i : (moments p g (n+1) i).1=row i := by
    induction n generalizing i with
    | zero => simp [moments,row,E]
    | succ n ih => change E (fun j ↦ g i j+(moments p g (n+1) j).1)=_
                   simp_rw [ih,add,center,add_zero]; rfl
  have seq n : E (fun i ↦ (moments p g (n+1) i).2)=e+n*D := by
    induction n with
    | zero => simp [moments,E,e]
    | succ n ih => change E (fun i ↦ E fun j ↦ (g i j)^2+2*g i j*(moments p g (n+1) j).1+
          (moments p g (n+1) j).2)=_
                   simp_rw [first,mul_assoc,add,scale,const,ih]; dsimp [D,e,c]; push_cast; ring
  have id : E (fun i ↦ E fun j ↦ (g i j+row j-row i)^2)=D := by
    have pt i j : (g i j+row j-row i)^2=(g i j)^2+2*(g i j*row j)+(row j)^2-
        (2*row i)*g i j-(2*row i)*row j+(row i)^2 := by ring
    simp only [pt,add,sub,scale,const,center,mul_zero,sub_zero]; change _=e+2*c
    have eq i : E (g i)=row i := rfl
    simp_rw [eq]; have h i : 2*row i*row i=2*(row i)^2 := by ring
    simp_rw [h,scale]; dsimp only [e,c]; ring
  have pos i : 0 ≤ E (fun j ↦ (g i j+row j-row i)^2) :=
    sum_nonneg fun j _ ↦ mul_nonneg (nn j) (sq_nonneg _)
  have non : 0 ≤ D := id ▸ sum_nonneg (fun i _ ↦ mul_nonneg (nn i) (pos i))
  refine ⟨fun n ↦ ⟨by simp_rw [first]; exact center,seq n⟩,non,⟨?_,?_⟩⟩
  · intro zero i j pi pj; rw [zero] at id
    have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (nn i) (pos i))).mp id i (mem_univ _)
    have h := (sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (nn j) (sq_nonneg (g i j+row j-row i)))).mp
      ((mul_eq_zero.mp z).resolve_left pi.ne') j (mem_univ _)
    have hj := (mul_eq_zero.mp h).resolve_left pj.ne'; nlinarith [sq_eq_zero_iff.mp hj]
  · intro cob; rw [← id]; apply sum_eq_zero; intro i _; by_cases zi : p i=0; · simp [zi]
    apply mul_eq_zero_of_right; apply sum_eq_zero; intro j _; by_cases zj : p j=0; · simp [zj]
    change p j*(g i j+row j-row i)^2=0
    rw [cob i j (lt_of_le_of_ne (nn i) (Ne.symm zi)) (lt_of_le_of_ne (nn j) (Ne.symm zj))]; ring

end MathlibExt.Probability.AdjacentSampleScoreRisk
