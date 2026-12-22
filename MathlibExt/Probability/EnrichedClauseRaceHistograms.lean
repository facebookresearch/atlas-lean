/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Enriched two-color witness races

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, clause-assignment sampling, p. 30. Vadhan samples clause and assignment pairs. The coupled
witness competitions and their multiplicity inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.EnrichedClauseRaceHistograms
open Finset Polynomial

/-- **Joint red-win mass in a base race and an enriched race on the same assignment.**
An atom $(r,b)$ has positive red and blue witness counts. Give red witnesses positive
weight $t$ in the first race and $u$ in the second; blue weights are one. The second
race has one additional red witness. Conditional on the atom the two draws are independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, clause-assignment sampling, p. 30. Vadhan samples clause-assignment occurrences. These
two biased witness races are defined here. -/
noncomputable def red (S : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (t u : ℝ) :=
  ∑ i∈S,w i*(t/(t+i.2/i.1))*(u/(u+i.2/(i.1+1)))

private theorem separate {I : Type*} (S : Finset I) (a w : I → ℝ) (pos : ∀ i ∈ S, 0 < a i)
    (eq : ∀ t : ℝ,0<t → (∑ i∈S,w i/(t+a i))=0) (j : I) (hj : j∈S) :
    (∑ i∈S,if a i=a j then w i else 0)=0 := by
  classical
  let A := S.image a; let M := fun z ↦ ∏ v∈A.erase z,(X+C v : ℝ[X])
  let P := ∑ i∈S,C (w i)*M (a i)
  have ev t : P.eval t=∑ i∈S,w i*∏ v∈A.erase (a i),(t+v) := by
    simp only [P,M,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X]
  have poly : P=0 := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℝ)).mono; intro t ht; change P.eval t=(0 : ℝ[X]).eval t
    rw [eval_zero,ev]; rw [← zero_mul (∏ v∈A,(t+v)),← eq t ht,sum_mul]
    apply sum_congr rfl; intro i hi
    have mem : a i∈A := mem_image_of_mem a hi
    rw [← mul_prod_erase A (fun v ↦ t+v) mem]; field_simp [(add_pos ht (pos i hi)).ne']
  have test := ev (-a j); rw [poly,eval_zero] at test
  let K := ∏ v∈A.erase (a j),(-a j+v)
  have nz : K≠0 := prod_ne_zero_iff.mpr (fun v hv h ↦ (mem_erase.mp hv).1 (by linarith))
  apply mul_right_cancel₀ nz; rw [zero_mul,sum_mul]; apply Eq.trans _ test.symm
  apply sum_congr rfl; intro i hi; by_cases e : a i=a j
  · simp [e,K]
  · simp only [e,↓reduceIte,zero_mul]; symm; apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm e,mem_image_of_mem a hj⟩); ring

/-- **One extra red witness makes the joint tilted surface identify both counts.**
Let the possible red and blue multiplicities range over a finite catalog of positive
pairs. Equality of joint red-win masses for every pair of positive tilts is equivalent
to equality of every catalog weight. Counts can even be positive real weights, and
the catalog coefficients need not be normalized. Both races must use the same latent
atom; marginal red-win curves from unpaired assignments are not the given observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, clause-assignment sampling, p. 30. Vadhan uses a family of clause-assignment pairs.
Recovery of both witness multiplicities by the enriched paired race is proved here. -/
theorem identify (S : Finset (ℝ × ℝ)) (w v : ℝ × ℝ → ℝ) (pos : ∀ i ∈ S, 0 < i.1 ∧ 0 < i.2) :
    (∀ t u : ℝ, 0 < t → 0 < u → red S w t u=red S v t u) ↔ ∀ i∈S,w i=v i := by
  classical
  let a := fun i : ℝ × ℝ ↦ i.2/i.1; let b := fun i : ℝ × ℝ ↦ i.2/(i.1+1)
  have pa i (h : i∈S) : 0<a i := div_pos (pos _ h).2 (pos _ h).1
  have pb i (h : i∈S) : 0<b i := div_pos (pos _ h).2 (by have := (pos _ h).1; linarith)
  constructor
  · intro obs i hi
    have eq t u (pt : 0<t) (pu : 0<u) : (∑ j∈S,((w j-v j)/(u+b j))/(t+a j))=0 := by
      apply mul_right_cancel₀ (mul_ne_zero pt.ne' pu.ne'); rw [zero_mul,sum_mul]
      have z := sub_eq_zero.mpr (obs t u pt pu); dsimp only [red] at z; rw [← sum_sub_distrib] at z
      convert z using 1; apply sum_congr rfl; intro j hj; dsimp [a,b]; ring
    have first u (pu : 0<u) :=
      separate S a (fun j ↦ (w j-v j)/(u+b j)) pa (fun t pt ↦ eq t u pt pu) i hi
    let weight := fun j ↦ if a j=a i then w j-v j else 0
    have second := separate S b weight pb (fun u pu ↦ by
      convert first u pu using 1; apply sum_congr rfl; intro j _
      by_cases h : a j=a i <;> simp [weight,h]) i hi
    rw [sum_eq_single i] at second
    · apply sub_eq_zero.mp; simpa only [weight,↓reduceIte] using second
    · intro j hj ne; by_cases B : b j=b i <;> simp only [B,ite_false,ite_true]
      by_cases A : a j=a i
      · exfalso; apply ne; have u := (div_eq_div_iff (pos j hj).1.ne' (pos i hi).1.ne').mp A
        have l := (div_eq_div_iff (by have := (pos j hj).1; linarith : j.1+1≠0)
          (by have := (pos i hi).1; linarith : i.1+1≠0)).mp B
        have y : j.2=i.2 := by linear_combination l-u
        apply Prod.ext _ y; apply mul_left_cancel₀ (pos i hi).2.ne'; rw [y] at u; linarith only [u]
      · simp [weight,A]
    · exact fun h ↦ (h hi).elim
  · intro eq t u _ _; dsimp only [red]; exact sum_congr rfl (fun i hi ↦ by rw [eq i hi])

end MathlibExt.Probability.EnrichedClauseRaceHistograms
