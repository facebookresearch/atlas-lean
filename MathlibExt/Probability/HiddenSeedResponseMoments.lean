/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identification from hidden-seed reuse

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan defines
extraction with a fresh independent seed, including a public-seed notion. The seed is hidden and
held fixed here; finite moment identification is derived separately.
-/

@[expose] public section
namespace MathlibExt.Probability.HiddenSeedResponseMoments
open Finset Polynomial
variable {I : Type*} [Fintype I]

/-- **Hidden-bias transcript mass.** For a finite index type $I$, real functions $p$ and $w$
on $I$ and natural numbers $a,b$, this is the finite sum
$$\sum_{i\in I} w_i\,p_i^{a}\,(1-p_i)^{b},$$
defined for arbitrary real $p$ and $w$. When each $p_i\in[0,1]$, each $w_i\ge0$ and
$\sum_i w_i=1$, it is the probability of one particular ordering of $a$ ones and $b$ zeros
when a bias $p_i$ is chosen once with probability $w_i$ and the bits are then independent
draws with that success probability; it carries no binomial factor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. The source
distinguishes retaining the seed from forgetting it. Here the same hidden seed is used in every
draw, unlike fresh-seed repetition. -/
noncomputable def prob (p w : I → ℝ) (a b : ℕ) := ∑ i,w i*(p i)^a*(1-p i)^b

/-- **Finite hidden-seed identification.** Suppose the possible biases on a finite grid
are distinct. If two seed mixtures agree on the all-ones transcript at every length strictly
below the number of grid points, their weights coincide at every grid point. Consequently
they give the same mass to every ordered transcript, even at longer lengths. Conversely
identical weights give identical all-ones data. Grid values in $[0,1]$ and normalized
nonnegative weights give the probability reading; the interpolation is algebraic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan defines
public-seed extraction with an independent seed. The hidden-grid identifiability theorem uses
repeated conditional Bernoulli draws and is derived here. -/
theorem identify (p u v : I → ℝ) (distinct : Function.Injective p) :
    (∀ k < Fintype.card I,prob p u k 0=prob p v k 0) ↔ u=v := by
  classical
  constructor
  · intro obs; funext i
    let T := univ.erase i
    let L : ℝ[X] := ∏ j ∈ T,(X-C (p j))
    have deg : L.natDegree ≤ T.card := by
      calc _ ≤ ∑ j ∈ T,(X-C (p j)).natDegree := natDegree_prod_le _ _
           _ ≤ ∑ _j ∈ T,1 := sum_le_sum
             (f := fun j ↦ (X-C (p j)).natDegree) (fun j _ ↦ natDegree_X_sub_C_le (p j))
           _ = _ := by simp
    have small : L.natDegree < Fintype.card I := by
      have non : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      dsimp [T] at deg; rw [card_erase_of_mem (mem_univ i),card_univ] at deg; omega
    have eval0 j (ne : j ≠ i) : L.eval (p j)=0 := by
      simp only [L,eval_prod,eval_sub,eval_X,eval_C]
      exact prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ _⟩) (sub_self _)
    have evali : L.eval (p i) ≠ 0 := by
      simp only [L,eval_prod,eval_sub,eval_X,eval_C]; apply prod_ne_zero_iff.mpr
      intro j hj; exact sub_ne_zero.mpr (fun e ↦ (mem_erase.mp hj).1 (distinct e).symm)
    have id (w : I → ℝ) :
        (∑ k ∈ range (L.natDegree+1),L.coeff k*prob p w k 0)=w i*L.eval (p i) := by
      simp only [prob,pow_zero,mul_one,mul_sum]; rw [sum_comm]
      have row j : (∑ k ∈ range (L.natDegree+1),L.coeff k*(w j*p j^k))=w j*L.eval (p j) := by
        rw [Polynomial.eval_eq_sum_range]; simp_rw [mul_sum]; apply sum_congr rfl; intro k _; ring
      simp_rw [row]; rw [sum_eq_single i]
      · intro j _ ne; rw [eval0 j ne,mul_zero]
      · simp
    have eq : (∑ k ∈ range (L.natDegree+1),L.coeff k*prob p u k 0)=
        ∑ k ∈ range (L.natDegree+1),L.coeff k*prob p v k 0 := by
      apply sum_congr rfl; intro k hk; rw [obs k (by have z := mem_range.mp hk; omega)]
    rw [id,id] at eq; exact mul_right_cancel₀ evali eq
  · rintro rfl k _; rfl

end MathlibExt.Probability.HiddenSeedResponseMoments
