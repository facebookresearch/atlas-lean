/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Unique simulation of a binary private experiment from randomized response.**
For two probability rows on a finite output alphabet and $k>1$, the two pointwise
inequalities $P\le kQ$, $Q\le kP$ are equivalent to simulation from the binary experiment
whose correct-report probability is $k/(k+1)$. The two postprocessing rows are unique,
including at zero masses. Every such experiment has total variation at most
$(k-1)/(k+1)$, and equality holds precisely when every occupied output saturates one of
the two privacy inequalities (zero columns satisfy both). No binary-output restriction
is imposed on the simulated experiment.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.1, p. 329 (binary experiments).
Proved here: the privacy factorization and its variation bound with equality cases.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem private_binary_factorization {X : Type*} [Fintype X] (p q : X → ℝ) (k : ℝ)
    (hk : 1 < k) (wp : ∑ i, p i = 1) (wq : ∑ i, q i = 1) :
    let row := fun a : X → ℝ => (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1
    let sim := fun (a b : X → ℝ) => ∀ i, (k+1)*p i = k*a i+b i ∧ (k+1)*q i = a i+k*b i
    let priv := ∀ i, p i ≤ k*q i ∧ q i ≤ k*p i
    (priv ↔ ∃! ab : (X → ℝ) × (X → ℝ), row ab.1 ∧ row ab.2 ∧ sim ab.1 ab.2) ∧
      (priv → (∑ i, |p i-q i|)/2 ≤ (k-1)/(k+1) ∧
        ((∑ i, |p i-q i|)/2 = (k-1)/(k+1) ↔ ∀ i, p i = k*q i ∨ q i = k*p i)) := by
  classical
  intro row sim priv
  have den := sub_pos.mpr hk; have plus : 0 < k+1 := by linarith
  let a := fun i => (k*p i-q i)/(k-1); let b := fun i => (k*q i-p i)/(k-1)
  have unique (u v : X → ℝ) (h : sim u v) i : u i = a i ∧ v i = b i := by
    obtain ⟨h1,h2⟩ := h i
    constructor <;> apply (eq_div_iff den.ne').mpr
    · apply mul_left_cancel₀ plus.ne'; linear_combination -k*h1+h2
    · apply mul_left_cancel₀ plus.ne'; linear_combination -k*h2+h1
  have equiv : priv ↔ ∃! ab : (X → ℝ) × (X → ℝ), row ab.1 ∧ row ab.2 ∧ sim ab.1 ab.2 := by
    constructor
    · intro h
      have sa : ∑ i, a i = 1 := by
        dsimp only [a]; rw [←sum_div,sum_sub_distrib,←mul_sum,wp,wq,mul_one,div_self den.ne']
      have sb : ∑ i, b i = 1 := by
        dsimp only [b]; rw [←sum_div,sum_sub_distrib,←mul_sum,wp,wq,mul_one,div_self den.ne']
      refine ⟨(a,b),⟨⟨fun i => div_nonneg (sub_nonneg.mpr (h i).2) den.le,sa⟩,
        ⟨fun i => div_nonneg (sub_nonneg.mpr (h i).1) den.le,sb⟩,?_⟩,?_⟩
      · intro i; dsimp only [a,b,Prod.fst,Prod.snd]; constructor <;> field_simp [den.ne'] <;> ring
      · rintro ⟨u,v⟩ ⟨_,_,s⟩; exact Prod.ext (funext fun i => (unique u v s i).1)
          (funext fun i => (unique u v s i).2)
    · rintro ⟨⟨u,v⟩,⟨su,sv,s⟩,_⟩ i
      obtain ⟨eu,ev⟩ := unique u v s i
      have aa := (le_div_iff₀ den).mp (eu ▸ su.1 i : 0 ≤ a i)
      have bb := (le_div_iff₀ den).mp (ev ▸ sv.1 i : 0 ≤ b i)
      simp only [zero_mul,sub_nonneg] at aa bb; exact ⟨bb,aa⟩
  refine ⟨equiv,?_⟩; intro h
  let slack := fun i => (k-1)*(p i+q i)-(k+1)*|p i-q i|
  have cell i : 0 ≤ slack i ∧ (slack i=0 ↔ p i=k*q i ∨ q i=k*p i) := by
    dsimp only [slack]; rcases le_total (p i) (q i) with le|le
    · rw [abs_of_nonpos (sub_nonpos.mpr le)]; constructor
      · linarith [(h i).2]
      · constructor
        · intro e; right; linarith
        · rintro (e|e) <;> nlinarith only [e,le,(h i).1,(h i).2,
            mul_le_mul_of_nonneg_left le (show 0 ≤ k by linarith)]
    · rw [abs_of_nonneg (sub_nonneg.mpr le)]; constructor
      · linarith [(h i).1]
      · constructor
        · intro e; left; linarith
        · rintro (e|e) <;> nlinarith only [e,le,(h i).1,(h i).2,
            mul_le_mul_of_nonneg_left le (show 0 ≤ k by linarith)]
  have total : ∑ i,slack i = 2*(k-1)-(k+1)*(∑ i,|p i-q i|) := by
    dsimp only [slack]; rw [sum_sub_distrib,←mul_sum,←mul_sum,sum_add_distrib,wp,wq]; ring
  have z := sum_nonneg (s:=univ) (fun i _ => (cell i).1)
  refine ⟨(le_div_iff₀ plus).mpr (by linarith only [total,z]),?_⟩
  rw [eq_div_iff plus.ne']; constructor
  · intro e i; have zero : ∑ j, slack j = 0 := by linarith only [e,total]
    exact (cell i).2.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => (cell j).1)).mp zero i (mem_univ _))
  · intro e; have zero := sum_eq_zero (s:=univ) fun i _ => (cell i).2.mpr (e i)
    linarith only [total,zero]

end InformationTheory
