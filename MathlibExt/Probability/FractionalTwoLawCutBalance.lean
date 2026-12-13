/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Directional two-law split with fractional shores

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines a cut by separated endpoints. Independent shore
randomization and the directional two-law optimum are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FractionalTwoLawCutBalance
open Finset

/-- **Mass of the left shore for a fractional rule.** A label $i$ receives the left
shore with probability $x_i$. A second, independently drawn ticket uses a fresh
coin. Thus, for ticket masses $p,q$, the directed separation probability is the
product of the left mass for $p$ and the complementary right mass for $q$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan describes cuts by endpoint separation. The fractional
independent-ticket shore mass is defined here. -/
noncomputable def mass {I : Type*} [Fintype I] (p x : I → ℝ) := ∑ i,p i*x i

private theorem tangent (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 ≤ c) (pd : 0 ≤ d)
    (support : b * c + a * d ≤ 2 * a * b) :
    c*d≤a*b ∧ (c*d=a*b ↔ c=a ∧ d=b) := by
  have n := add_nonneg (mul_nonneg pb.le pc) (mul_nonneg pa.le pd)
  have sz := mul_nonneg (sub_nonneg.mpr support) (add_nonneg n (by positivity : 0≤2*a*b))
  have bound : 4*(a*b)*(c*d)≤4*(a*b)*(a*b) := by nlinarith only [sz,sq_nonneg (b*c-a*d)]
  refine ⟨le_of_mul_le_mul_left bound (by positivity),?_,?_⟩
  · intro e; have eq : b*c=a*d := by
      by_contra ne
      have h : 4*a*b*(c*d)=4*a*b*(a*b) := by rw [e]
      nlinarith only [sz,h,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    have same : b*c+a*d=2*a*b := by
      have h : 4*a*b*(c*d)=4*a*b*(a*b) := by rw [e]
      apply (pow_left_inj₀ n (by positivity : 0≤2*a*b) (by decide : 2≠0)).mp
      nlinarith only [sq_nonneg (b*c-a*d),congrArg (fun z : ℝ ↦ z^2) eq,h,
        mul_eq_zero_of_left (sub_eq_zero.mpr eq) (b*c-a*d)]
    constructor
    · apply mul_left_cancel₀ pb.ne'; linarith only [eq,same]
    · apply mul_left_cancel₀ pa.ne'; linarith only [eq,same]
  · rintro ⟨rfl,rfl⟩; rfl

/-- **An endogenous ratio threshold characterizes every optimal fractional cut.**
On finitely many labels, suppose a feasible reference split has positive left and right masses
$a,b$. It maximizes the directional two-ticket product if and only if labels with $b p_i>a q_i$
go entirely left and labels with $b p_i<a q_i$ entirely right. At any such maximizing split, a
competitor ties exactly when it fixes all strict labels and preserves the two retained totals.
Tied labels may exchange mass. This is a product objective, not a max-min balance of the two
retained totals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines cuts for graph endpoints. The self-consistent
threshold and the full equality test for independent two-law tickets are derived here. -/
theorem optimal {I : Type*} [Fintype I] (p q x : I → ℝ) (weights : ∀ i, 0 < p i ∧ 0 < q i)
    (valid : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    let A := mass p; let B := fun z ↦ mass q (fun i ↦ 1-z i)
    let ok := fun z : I → ℝ ↦ ∀ i,z i∈Set.Icc (0:ℝ) 1
    let k := fun i ↦ B x*p i-A x*q i
    let rule := ∀ i,(0<k i → x i=1) ∧ (k i<0 → x i=0)
    0<A x → 0<B x → ((∀ z,ok z → A z*B z≤A x*B x) ↔ rule) ∧
      (rule → ∀ z,ok z → (A z*B z=A x*B x ↔
        A z=A x ∧ B z=B x ∧ ∀ i,k i≠0 → z i=x i)) := by
  classical
  intro A B ok k rule pa pb
  have changeAt i (s : ℝ) : let z := fun j ↦ x j+(if j=i then s else 0)
      A z=A x+p i*s ∧ B z=B x-q i*s := by
    intro z; dsimp only [A,B,mass,z]; constructor
    · simp [mul_add,sum_add_distrib,mul_ite]
    · simp_rw [sub_add_eq_sub_sub,mul_sub,sum_sub_distrib,mul_ite]; simp
  have sufficient (r : rule) z (feasible : ok z) : A z*B z≤A x*B x ∧
      (A z*B z=A x*B x ↔ A z=A x ∧ B z=B x ∧ ∀ i,k i≠0 → z i=x i) := by
    have each i : 0≤k i*(x i-z i) := by
      rcases lt_trichotomy (k i) 0 with h|h|h
      · rw [(r i).2 h]
        exact mul_nonneg_of_nonpos_of_nonpos h.le (by linarith only [(feasible i).1])
      · simp only [h,zero_mul,le_refl]
      · rw [(r i).1 h]; exact mul_nonneg h.le (sub_nonneg.mpr (feasible i).2)
    have sum : (∑ i,k i*(x i-z i))=B x*(A x-A z)+A x*(B x-B z) := by
      have one i : k i*(x i-z i)=B x*(p i*x i)-B x*(p i*z i)+
          (A x*(q i*(1-x i))-A x*(q i*(1-z i))) := by dsimp only [k]; ring
      simp only [one,sum_add_distrib,sum_sub_distrib,←mul_sum]; dsimp only [A,B,mass]; ring
    have sign := sum_nonneg (s:=univ) (fun i _ ↦ each i)
    have left : 0≤A z := sum_nonneg (fun i _ ↦ mul_nonneg (weights i).1.le (feasible i).1)
    have right : 0≤B z := sum_nonneg (fun i _ ↦ mul_nonneg (weights i).2.le
      (sub_nonneg.mpr (feasible i).2))
    have b := tangent _ _ _ _ pa pb left right (by rw [sum] at sign; linarith only [sign])
    refine ⟨b.1,?_,?_⟩
    · intro e; obtain ⟨a,c⟩ := b.2.mp e; refine ⟨a,c,?_⟩; intro i ne
      have h := single_le_sum (s:=univ) (fun j _ ↦ each j) (mem_univ i)
      rw [sum,a,c] at h; have eq : k i*(x i-z i)=0 := by linarith only [h,each i]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ne)).symm
    · rintro ⟨a,c,_⟩; rw [a,c]
  refine ⟨⟨?_,fun r z f ↦ (sufficient r z f).1⟩,fun r z f ↦ (sufficient r z f).2⟩
  intro best i
  have bound (s : ℝ) (lo : 0≤x i+s) (hi : x i+s≤1) : s*(k i-p i*q i*s)≤0 := by
    let z := fun j ↦ x j+(if j=i then s else 0)
    have f : ok z := by
      intro j; by_cases e : j=i
      · subst j; simpa only [z,ite_true,Set.mem_Icc] using And.intro lo hi
      · simpa only [z,ite_eq_right e,add_zero] using valid j
    have b := best z f; obtain ⟨a,c⟩ := changeAt i s; change A z=_ at a; change B z=_ at c
    rw [a,c] at b; dsimp only [k]; linarith only [b]
  have den : 0<2*(p i*q i) := by have := (weights i).1; have := (weights i).2; positivity
  constructor
  · intro pos; by_contra ne; have room := lt_of_le_of_ne (valid i).2 ne
    let s := min (1-x i) (k i/(2*(p i*q i)))
    have ps : 0<s := lt_min (sub_pos.mpr room) (div_pos pos den)
    have u : s≤1-x i := min_le_left ..
    have h := (le_div_iff₀ den).mp (min_le_right (1-x i) (k i/(2*(p i*q i))))
    change s*_≤_ at h; have v := bound s (by linarith only [(valid i).1,ps]) (by linarith only [u])
    exact (not_lt_of_ge v) (mul_pos ps (by linarith only [pos,h]))
  · intro neg; by_contra ne; have room := lt_of_le_of_ne (valid i).1 (Ne.symm ne)
    let s := min (x i) (-k i/(2*(p i*q i)))
    have ps : 0<s := lt_min room (div_pos (by linarith only [neg]) den)
    have u : s≤x i := min_le_left ..
    have h := (le_div_iff₀ den).mp (min_le_right (x i) (-k i/(2*(p i*q i))))
    change s*_≤_ at h
    have v := bound (-s) (by linarith only [u]) (by linarith only [(valid i).2,ps])
    exact (not_lt_of_ge v) (mul_pos_of_neg_of_neg (by linarith only [ps])
      (by linarith only [neg,h]))

end MathlibExt.Probability.FractionalTwoLawCutBalance
