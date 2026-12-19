/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A signed iid difference histogram can conceal a difference of arbitrarily late moment order.**
For any odd $n\ge3$, tilt the $n$-flip binomial counts in opposite directions according
to parity, then add the same independent asymmetric bit. These are strictly positive
laws on all sites zero through $n+1$. Their signed iid differences have the same
generating function. The two count generating functions differ by exactly a factor
of $(1-z)^n$ times a linear function nonzero at one. Thus even after matching the
first $n-1$ factorial moments the sources need not coincide or be reflections. The
extra site is necessary: at degree at most $n$ an order-$n$ discrepancy is a pure
power, and equal difference transforms then force full reflection.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, uses independent draws from the same finite
law. The construction hiding an oriented moment from the whole difference distribution is proved
here. -/
theorem late_moment_homometric_laws (n : ℕ) (odd : Odd n) (size : 3 ≤ n) :
    let w := fun (e : ℝ) (i : ℕ) => (n.choose i:ℝ)*(2+e*(-1)^i)
    let G := fun e z : ℝ => ((1+2*z)/(6*(2:ℝ)^n))*(∑ i∈range (n+1),w e i*z^i)
    let D := fun e z : ℝ => G e z*G e z⁻¹
    (∀ i≤n,0<w 1 i ∧ 0<w (-1) i) ∧ G 1 1=1 ∧ G (-1) 1=1 ∧
      (∀ z>0,D 1 z=D (-1) z) ∧
      (∀ z : ℝ,G 1 z-G (-1) z=(1+2*z)*(1-z)^n/(3*(2:ℝ)^n)) ∧
      G 1 2≠2^(n+1)*G (-1) (1/2) ∧
      ∀ F H : ℝ → ℝ,∀ c ≠ (0:ℝ), (∀ z>0,F z-H z=c*(1-z)^n) →
        (∀ z>0,F z*F z⁻¹=H z*H z⁻¹) → ∀ z>0,z^n*F z⁻¹=H z := by
  intro w G D; have dn : (2:ℝ)^n≠0 := pow_ne_zero _ (by norm_num)
  have raw t : (∑ i∈range (n+1),(n.choose i:ℝ)*t^i)=(1+t)^n := by
    rw [add_comm (1:ℝ) t,add_pow]; simp [mul_comm]
  have shape e z : G e z=(1+2*z)/(6*(2:ℝ)^n)*(2*(1+z)^n+e*(1-z)^n) := by
    dsimp only [G]; congr 1; rw [←raw,show 1-z=1+(-z) by ring,←raw,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro i _; dsimp only [w]; rw [show -z=(-1)*z by ring,mul_pow]; ring
  have posE e (h : e=1 ∨ e= -1) i (hi : i≤n) : 0<w e i := by
    have b : 0<(n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
    have aa : |(-1:ℝ)^i|=1 := by rw [abs_pow]; norm_num
    have ⟨sign,top⟩ := abs_le.mp aa.le
    dsimp only [w]; apply mul_pos b; rcases h with rfl|rfl <;> linarith
  have rev z (pz : 0<z) : G 1 z*(z+2)=z^(n+1)*G (-1) z⁻¹*(1+2*z) := by
    rw [shape,shape,show 1+z⁻¹=(z+1)/z by field_simp,show 1-z⁻¹= -(1-z)/z by field_simp; ring,
      div_pow,div_pow,odd.neg_pow]; field_simp [pz.ne',dn]; rw [add_comm z 1,pow_succ]; ring
  have rev' z (pz : 0<z) : G (-1) z*(z+2)=z^(n+1)*G 1 z⁻¹*(1+2*z) := by
    rw [shape,shape,show 1+z⁻¹=(z+1)/z by field_simp,show 1-z⁻¹= -(1-z)/z by field_simp; ring,
      div_pow,div_pow,odd.neg_pow]; field_simp [pz.ne',dn]; rw [add_comm z 1,pow_succ]; ring
  have norm e : G e 1=1 := by rw [shape]; norm_num [show n≠0 by omega,dn]; field_simp; ring
  refine ⟨fun i h => ⟨posE _ (Or.inl rfl) _ h,posE _ (Or.inr rfl) _ h⟩,norm _,norm _,?_,?_,?_,?_⟩
  · intro z pz; dsimp only [D]; apply mul_right_cancel₀ (show z+2≠0 by positivity)
    linear_combination G 1 z⁻¹*(rev z pz)-G (-1) z⁻¹*(rev' z pz)
  · intro z; rw [shape,shape]; ring
  · intro e; have r := rev 2 (by norm_num); norm_num at r
    have h : 0<G (-1) (1/2) := by
      dsimp only [G]; apply mul_pos (by positivity); apply sum_pos'
      · intro i hi
        exact mul_nonneg (posE _ (Or.inr rfl) _ (by have := mem_range.mp hi; omega)).le
          (by positivity)
      · exact ⟨0,by simp,by simpa using posE _ (Or.inr rfl) 0 (Nat.zero_le n)⟩
    have t : 0<(2:ℝ)^(n+1)*G (-1) (1/2) := mul_pos (by positivity) h
    rw [e] at r; norm_num [one_div] at *; linarith only [r,t]
  · intro F H c nz diff same z pz; by_cases one : z=1
    · subst z; simp only [one_pow,inv_one,one_mul]
      apply sub_eq_zero.mp; simpa [show n≠0 by omega] using diff 1 (by norm_num)
    have d := diff z pz; have inv := diff z⁻¹ (inv_pos.mpr pz)
    rw [show 1-z⁻¹= -(1-z)/z by field_simp; ring,div_pow,odd.neg_pow] at inv
    have inv' : z^n*(F z⁻¹-H z⁻¹)= -(F z-H z) := by
      rw [d,inv]; field_simp [pz.ne']
    have non : F z-H z≠0 := by
      rw [d]; exact mul_ne_zero nz (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm one)))
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left non
    linear_combination z^n*(same z pz)-H z*inv'

end MathlibExt.Probability
