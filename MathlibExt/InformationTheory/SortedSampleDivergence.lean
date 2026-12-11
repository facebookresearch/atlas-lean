/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Keeping all order statistics preserves iid relative entropy.**
On a finite linearly ordered alphabet let $p$ be a probability law and $q$ a strictly
positive reference law. Sort the $n$ draws in nondecreasing order. The relative entropy in
nats between the two resulting laws on sorted words is exactly $nD(p\Vert q)$. Equal values
may occur and zero draw count is allowed. An unattainable sorted output contributes zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.19(a), (I.3), p. 178. The exercise asks about the
divergence between order statistics of iid real-valued samples. Sorting by an arbitrary finite
linear order, including ties, zero input masses and the empty sample, with divergence in nats,
is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sorted_sample_divergence {X : Type*} [Fintype X] [LinearOrder X]
    (p q : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (pn : ∑ i, p i = 1)
    (qn : ∑ i, q i = 1) (n : ℕ) :
    let order := fun w : Fin n → X => w ∘ Tuple.sort w
    let mass := fun r (w : Fin n → X) => ∏ i, r (w i)
    let sorted := fun r z => ∑ w, if order w = z then mass r w else 0
    (∀ z, 0 ≤ sorted p z) ∧ (∑ z, sorted p z) = 1 ∧ (∑ z, sorted q z) = 1 ∧
      (∑ z, sorted p z * log (sorted p z / sorted q z)) = n * ∑ i, p i * log (p i / q i) := by
  classical
  intro order mass sorted
  have perm r w : mass r (order w)=mass r w := (Equiv.prod_comp (Tuple.sort w) (fun i => r (w i)))
  have push r (f : (Fin n → X) → ℝ) : (∑ z,sorted r z*f z)=∑ w,mass r w*f (order w) := by
    dsimp only [sorted]
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    simp [ite_mul]
  have norm r (rn : ∑ i,r i=1) : ∑ z,sorted r z=1 := by
    have e := push r (fun _ => 1)
    simp only [mul_one] at e
    rw [e]
    dsimp [mass]
    rw [← Fintype.sum_pow,rn,one_pow]
  let C := fun z => (univ.filter fun w => order w=z).card
  have fiber r z : sorted r z=C z*mass r z := by
    have e w : (if order w=z then mass r w else 0)=(if order w=z then mass r z else 0) := by
      split <;> rename_i h <;> first | rw [← h,perm] | rfl
    dsimp only [sorted]; simp_rw [e]; simp [C,sum_ite]
  have ratio w : sorted p (order w)/sorted q (order w)=mass p w/mass q w := by
    have cp : 0<C (order w) := card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [fiber,fiber,perm,perm,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr cp.ne')]
  have e w : mass p w*log (mass p w/mass q w)=mass p w*∑ j,log (p (w j)/q (w j)) := by
    by_cases zero : mass p w=0
    · simp [zero]
    have pos j : p (w j)≠0 := fun h => zero (prod_eq_zero (mem_univ j) h)
    dsimp only [mass]; rw [← prod_div_distrib,log_prod fun j _ => div_ne_zero (pos j) (hq _).ne']
  have column (j : Fin n) : (∑ w,mass p w*log (p (w j)/q (w j))) = ∑ x,p x*log (p x/q x) := by
    let f := fun (i : Fin n) x => p x*(if i=j then log (p x/q x) else 1)
    have row w : (∏ i,f i (w i)) = mass p w*log (p (w j)/q (w j)) := by
      dsimp only [f,mass]
      rw [prod_mul_distrib]
      simp
    have tot i : (∑ x,f i x)=if i=j then ∑ x,p x*log (p x/q x) else 1 := by
      by_cases eq : i=j <;> simp [f,eq,pn]
    simp_rw [← row]; rw [← Fintype.prod_sum]; simp_rw [tot]; simp
  have non z : 0 ≤ sorted p z := sum_nonneg fun w _ => by
    split <;> first | exact prod_nonneg fun i _ => hp _ | rfl
  refine ⟨non,norm _ pn,norm _ qn,?_⟩; rw [push p (fun z => log (sorted p z/sorted q z))]
  simp_rw [ratio,e,mul_sum]; rw [sum_comm]; simp_rw [column]; simp [mul_sum]

end InformationTheory
