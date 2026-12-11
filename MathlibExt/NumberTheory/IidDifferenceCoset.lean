/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformation
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Abel

/-!
# Independence of a sample and its difference from an independent copy

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §6.1, proof of Lemma 6.1.
-/

namespace InformationTheory
open Finset
open scoped ENNReal

private lemma map_involution {α : Type*} [Finite α] (p : PMF α) (f : α → α)
    (hf : Function.Involutive f) (x : α) : (p.map f) x = p (f x) := by
  classical
  let := Fintype.ofFinite α
  rw [PMF.map_apply,tsum_fintype,sum_eq_single (f x)]
  · simp [hf x]
  · intro y _ hy; exact ite_eq_right fun h => hy (by rw [h,hf])
  · simp

private def periods {G : Type*} [AddCommGroup G] (μ : PMF G) : AddSubgroup G where
  carrier := {h | ∀ z, μ (z+h) = μ z}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb z; rw [←add_assoc,hb,ha]
  neg_mem' := by intro a ha z; have H := ha (z+ -a); simpa using H.symm

open scoped Classical in
/-- **Independence of an iid difference characterizes uniform cosets.**
For a finite abelian group $G$, take two independent samples $X,Y$ with the same mass
function $\mu$. Let $J$ be the joint law of $(X,X-Y)$ and $\nu$ the law of $X-Y$. The
factorization $J=\mu\otimes\nu$ holds exactly when $\mu$ is uniform on one coset $a+H$
of an additive subgroup $H\le G$. In the forward direction one can take $H$ to be the
subgroup of translations preserving every atom mass.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §6.1, proof of Lemma 6.1, p. 30, for the stabilizer argument. The finite abelian group equivalence, including its converse, is derived here. -/
public theorem iid_difference_independent_iff_uniform_coset {G : Type*} [AddCommGroup G]
    [Fintype G] (μ : PMF G) :
    let J := (prodJoint μ μ).map (fun z : G × G => (z.1, z.1 - z.2))
    J = prodJoint μ (J.map Prod.snd) ↔ ∃ (a : G) (H : AddSubgroup G),
      let C := univ.filter fun x : G => x - a ∈ H
      ∃ hC : C.Nonempty, μ = PMF.uniformFinset C hC := by
  classical
  intro J
  let ν := J.map Prod.snd
  have joint (x z : G) : J (x,z) = μ x * μ (x-z) := by
    rw [map_involution (prodJoint μ μ) _ (fun y => by cases y; simp),prodJoint_apply]
  have sumone : ∑ x, μ x = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  constructor
  · intro fac
    have atom (x z : G) (hx : μ x ≠ 0) : μ (x-z) = ν z := by
      have H := congrArg (fun q : PMF (G × G) => q (x,z)) fac
      change J (x,z) = (prodJoint μ ν) (x,z) at H
      rw [joint,prodJoint_apply] at H; exact (ENNReal.mul_right_inj hx (μ.apply_ne_top x)).mp H
    obtain ⟨a,ha⟩ := μ.support_nonempty
    have ha' := (PMF.mem_support_iff μ a).mp ha
    let H := periods μ
    let C := univ.filter fun x : G => x-a ∈ H
    have supp (x : G) : μ x ≠ 0 ↔ x-a ∈ H := by
      constructor
      · intro hx z
        have eq := (atom x (a-z) hx).trans (atom a (a-z) ha').symm
        convert eq using 2 <;> abel
      · intro hx; have eq := hx a
        change μ (a+(x-a)) = μ a at eq; rw [show a+(x-a)=x by abel] at eq
        exact eq ▸ ha'
    have eqmass {x : G} (hx : x ∈ C) : μ x = μ a := by
      have Hx := (mem_filter.mp hx).2
      have eq := Hx a; change μ (a+(x-a))=μ a at eq
      simpa using eq
    have law (x : G) : μ x = if x ∈ C then μ a else 0 := by
      split
      · exact eqmass ‹_›
      · by_contra hh; exact ‹x ∉ C› (mem_filter.mpr ⟨mem_univ _,(supp x).mp hh⟩)
    have hC : C.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
    have sumC : (C.card : ℝ≥0∞)*μ a = 1 := by
      calc _ = ∑ x, (if x ∈ C then μ a else 0) := by simp
           _ = 1 := (sum_congr rfl fun x _ => (law x).symm).trans sumone
    have cn : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
    have realC := congrArg ENNReal.toReal sumC
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one] at realC
    have hatom : μ a = (C.card : ℝ≥0∞)⁻¹ := by
      have hfin : (C.card : ℝ≥0∞)⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hC.card_pos.ne')
      apply (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top _) hfin).mp
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
      exact (eq_div_iff cn).mpr (by rwa [mul_comm])
    refine ⟨a,H,hC,?_⟩; change μ = PMF.uniformFinset C hC
    ext x; rw [PMF.uniformFinset_apply,←hatom]; exact law x
  · rintro ⟨a,H,hC,hu⟩
    let C := univ.filter fun x : G => x-a ∈ H
    let v := μ.map (fun y => a-y)
    have vval (z : G) : v z = μ (a-z) := map_involution μ _ (fun y => by simp) z
    have mass (x : G) : μ x = if x ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0 := by
      simpa only [hu] using PMF.uniformFinset_apply C hC x
    have fac : J = prodJoint μ v := by
      ext ⟨x,z⟩; rw [joint,prodJoint_apply,vval]
      by_cases hx : x ∈ C
      · have hd := (mem_filter.mp hx).2
        have heq : x-z ∈ C ↔ a-z ∈ C := by
          simp only [C,mem_filter,mem_univ,true_and]
          rw [show x-z-a = (x-a)+(a-z-a) by abel, H.add_mem_cancel_left hd]
        rw [mass (x-z),mass (a-z)]; simp only [heq]
      · rw [mass x,ite_eq_right hx,zero_mul,zero_mul]
    have marginal : ν = v := by
      ext z; change (J.map Prod.snd) z = v z
      rw [fac,PMF.map_snd_apply]; simp only [prodJoint_apply,←sum_mul,sumone,one_mul]
    change J = prodJoint μ ν; rwa [marginal]

end InformationTheory
