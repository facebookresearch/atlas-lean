/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial
open scoped BigOperators

private lemma ratioRigidity (R : ℝ → ℝ) (K : ℝ) (bound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, R x ≤ K)
    (double : ∀ x ∈ Set.Ioo (0 : ℝ) 1, R (x ^ 2) = (R x) ^ 2) (x : ℝ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : R x ≤ 1 := by
  by_contra! big
  have dom k : x^(2^k:ℕ)∈Set.Ioo (0:ℝ) 1 :=
    ⟨pow_pos hx.1 _,pow_lt_one₀ hx.1.le hx.2 (pow_ne_zero _ (by decide))⟩
  have it k : R (x^(2^k:ℕ))=(R x)^(2^k:ℕ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul,pow_mul,double _ (dom k),ih]
  obtain ⟨k,more⟩ := pow_unbounded_of_one_lt K big
  have le : (R x)^k≤(R x)^(2^k:ℕ) := pow_le_pow_right₀ big.le (k.lt_two_pow_self.le)
  exact more.not_ge (le.trans ((it k) ▸ bound _ (dom k)))

/-- **Tilted collision probabilities identify an anchored integer energy histogram.**
A finite collection of individual labels has nonnegative integer energy bounded by $n$;
there is at least one label of energy zero. At tilt $0<x<1$, each label of energy $j$
receives probability proportional to $x^j$. The chance that two independent draws
pick the very same label, not merely the same energy, determines all energy counts
when supplied for every such tilt. Labels at the same energy may occur with arbitrary
multiplicity. Without anchoring the minimum, a common shift would leave collisions unchanged.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite probability weights. The
inverse from collision probabilities of exponentially reweighted individual labels is proved
here. -/
theorem tilt_collision_histogram (n : ℕ) (a b : Fin (n + 1) → ℕ) (pa : 0 < a 0) (pb : 0 < b 0) :
    let Z := fun (c : Fin (n+1) → ℕ) x => ∑ i,(c i:ℝ)*x^i.val
    let C := fun c x => (∑ i,(c i:ℝ)*(x^i.val/Z c x)^2)
    (∀ x∈Set.Ioo (0:ℝ) 1,C a x=C b x) ↔ a=b := by
  intro Z C
  have lower c x (hx : x∈Set.Ioo (0:ℝ) 1) : (c 0:ℝ)≤Z c x := by
    have nn (i : Fin (n+1)) := mul_nonneg (Nat.cast_nonneg (c i)) (pow_nonneg hx.1.le i.val)
    have bound := single_le_sum (s := univ) (fun i _ => nn i) (mem_univ 0)
    simpa only [Fin.val_zero,pow_zero,mul_one] using bound
  have upper c x (hx : x∈Set.Ioo (0:ℝ) 1) : Z c x≤∑ i,(c i:ℝ) := by
    apply sum_le_sum; intro i _
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  have form c x : C c x=Z c (x^2)/(Z c x)^2 := by
    dsimp only [C,Z]; rw [sum_div]; apply sum_congr rfl; intro i _
    rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm 2 i.val]; ring
  have side (c d : Fin (n+1) → ℕ) (hc : 0<c 0) (hd : 0<d 0)
      (eq : ∀ x∈Set.Ioo (0:ℝ) 1,C c x=C d x) x (hx : x∈Set.Ioo (0:ℝ) 1) : Z c x≤Z d x := by
    let R := fun t => Z c t/Z d t
    have pd t (ht : t∈Set.Ioo (0:ℝ) 1) : 0<Z d t := (Nat.cast_pos.mpr hd).trans_le (lower d t ht)
    have pc t (ht : t∈Set.Ioo (0:ℝ) 1) : 0<Z c t := (Nat.cast_pos.mpr hc).trans_le (lower c t ht)
    have bd t (ht : t∈Set.Ioo (0:ℝ) 1) : R t≤(∑ i,(c i:ℝ))/(d 0) :=
      div_le_div₀ (sum_nonneg (fun i _ => Nat.cast_nonneg (c i))) (upper _ _ ht)
        (Nat.cast_pos.mpr hd) (lower _ _ ht)
    have db t (ht : t∈Set.Ioo (0:ℝ) 1) : R (t^2)=(R t)^2 := by
      have h := eq t ht; rw [form,form] at h
      have h2 : t^2∈Set.Ioo (0:ℝ) 1 := ⟨pow_pos ht.1 _,pow_lt_one₀ ht.1.le ht.2 (by decide)⟩
      dsimp only [R]; rw [div_pow,div_eq_div_iff (pd _ h2).ne' (pow_ne_zero _ (pd _ ht).ne')]
      have e := (div_eq_div_iff (pow_ne_zero _ (pc _ ht).ne') (pow_ne_zero _ (pd _ ht).ne')).mp h
      exact e.trans (by ring)
    exact (div_le_one (pd x hx)).mp (ratioRigidity R _ bd db x hx)
  refine ⟨fun eq => ?_,fun e x _ => e ▸ rfl⟩
  have eqZ x (hx : x∈Set.Ioo (0:ℝ) 1) := le_antisymm (side a b pa pb eq x hx)
    (side b a pb pa (fun t ht => (eq t ht).symm) x hx)
  let P := fun (c : Fin (n+1) → ℕ) => ∑ i,Polynomial.C (c i:ℝ)*X^i.val
  have polys : P a=P b := by
    apply Polynomial.eq_of_infinite_eval_eq; apply (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).mono
    intro x hx; simpa [P,Z,eval_finsetSum] using eqZ x hx
  have coef c (i : Fin (n+1)) : (P c).coeff i.val=c i := by
    dsimp only [P]; rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
    simp only [←Fin.ext_iff,sum_ite_eq,mem_univ,ite_true]
  funext i; have e := congrArg (fun p : ℝ[X] => p.coeff i.val) polys
  exact_mod_cast (coef a i).symm.trans (e.trans (coef b i))

end MathlibExt.Probability
