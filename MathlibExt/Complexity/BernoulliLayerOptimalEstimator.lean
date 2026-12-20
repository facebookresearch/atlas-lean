/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Layer averaging gives the unique minimum-variance unbiased statistic of an unknown coin.**
For $n$ independent tosses with any common interior bias, index observations by their head
sets. Specify the target expectation by its Bernstein coefficients $c_j$ on the count layers.
A statistic is unbiased at every bias exactly when its layer averages are $c_j$. The score
that reports $c_j$ on count $j$ uniquely minimizes variance at each interior bias among all
such estimators. The excess variance equals the mean squared deviation from this count score.

Source: the Lehmann–Scheffé theorem for $n$ Bernoulli trials, whose head count is a complete
sufficient statistic for an interior bias: E. L. Lehmann and H. Scheffé, *Completeness, similar
regions, and unbiased estimation. Part I*, Sankhyā 10 (1950), 305–340 (not read; unverified);
see E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer, 1998, p. 87
(not read; unverified). The theorem gives the uniqueness and minimality of the unbiased
statistic that depends only on the head count, and the coefficient criterion for unbiasedness is
the completeness argument for that count. The Lean proof also gives the exact excess variance. -/
theorem bernoulli_layer_optimal_estimator (n : ℕ) (c : Fin (n + 1) → ℝ) :
    let rank := fun S : Finset (Fin n) =>
      (⟨S.card,by simpa using Nat.lt_succ_of_le S.card_le_univ⟩ : Fin (n+1))
    let L := fun j : Fin (n+1) => (univ : Finset (Fin n)).powersetCard j.val
    let R := fun S => c (rank S)
    let E := fun (t : ℝ) (f : Finset (Fin n) → ℝ) =>
      (∑ j : Fin (n+1), t^j.val*(∑ S∈L j,f S))/(1+t)^n
    let target := fun t : ℝ => (∑ j : Fin (n+1),t^j.val*(n.choose j.val:ℝ)*c j)/(1+t)^n
    let unbiased := fun f => ∀ t : ℝ,0<t → E t f=target t
    let V := fun t f => E t (fun S => (f S-target t)^2)
    unbiased R ∧ (∀ f,unbiased f ↔ ∀ j,(∑ S∈L j,f S)=(n.choose j.val:ℝ)*c j) ∧
      ∀ f,unbiased f → ∀ t : ℝ,0<t → V t f=V t R+E t (fun S => (f S-R S)^2) ∧
        V t R≤V t f ∧ (V t R=V t f ↔ R=f) := by
  classical
  intro rank L R E target unbiased V
  have mem S : S∈L (rank S) := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  have atS j S (hs : S∈L j) : R S=c j := congrArg c (Fin.ext (mem_powersetCard.mp hs).2)
  have card j : (L j).card=n.choose j.val := by simp [L]
  have criterion f : unbiased f ↔ ∀ j,(∑ S∈L j,f S)=(n.choose j.val:ℝ)*c j := by
    constructor
    · intro un; let z := fun j : Fin (n+1) => (j.val:ℝ)+1
      have inj : Function.Injective z := fun i j e =>
        Fin.ext (by dsimp only [z] at e; exact_mod_cast add_right_cancel e)
      let d := fun j => (∑ S∈L j,f S)-(n.choose j.val:ℝ)*c j
      have zero := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (v := d) inj (fun i => by
        have pos : 0<z i := by dsimp [z]; positivity
        have eq := (div_left_inj₀ (by positivity : (1+z i)^n≠0)).mp (un (z i) pos)
        dsimp only [d]; simp_rw [mul_sub,sum_sub_distrib,←mul_assoc]; exact sub_eq_zero.mpr eq)
      intro j; exact sub_eq_zero.mp (congrFun zero j)
    · intro cond t _; dsimp only [E,target]; simp_rw [cond,mul_assoc]
  have good := (criterion R).mpr (fun j => by
    rw [sum_congr rfl (fun S hs => atS j S hs),sum_const,nsmul_eq_mul,card])
  refine ⟨good,criterion,?_⟩; intro f un t pos
  have orth j : (∑ S∈L j,(f S-R S))=0 := by
    rw [sum_sub_distrib,(criterion f).mp un,(criterion R).mp good,sub_self]
  have pt j S (hs : S∈L j) : (f S-target t)^2=
      (R S-target t)^2+(f S-R S)^2+2*(c j-target t)*(f S-R S) := by rw [atS j S hs]; ring
  have cell j : (∑ S∈L j,(f S-target t)^2)=(∑ S∈L j,(R S-target t)^2)+∑ S∈L j,(f S-R S)^2 := by
    rw [sum_congr rfl (fun S hs => pt j S hs)]
    simp only [sum_add_distrib,←mul_sum,orth,mul_zero,add_zero]
  let d := fun S => (f S-R S)^2
  have gap : V t f=V t R+E t d := by
    dsimp only [V,E,d]
    simp_rw [cell,mul_add,sum_add_distrib,add_div]
  have nn (j : Fin (n+1)) : 0≤t^j.val*∑ S∈L j,d S :=
    mul_nonneg (pow_nonneg pos.le _) (sum_nonneg fun _ _ => sq_nonneg _)
  have nonneg : 0≤E t d := div_nonneg (sum_nonneg fun j _ => nn j) (by positivity)
  refine ⟨gap,by linarith only [gap,nonneg],⟨?_,fun e => congrArg (V t) e⟩⟩
  intro eq; have zero : E t d=0 := by linarith only [eq,gap]
  have den : (1+t)^n≠0 := by positivity
  have num := (div_eq_zero_iff.mp zero).resolve_right den
  have row j := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp num j (mem_univ _)
  funext S; have v := (mul_eq_zero.mp (row (rank S))).resolve_left (pow_ne_zero _ pos.ne')
  have h := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (f x-R x))).mp v S (mem S)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h)).symm

end MathlibExt.Probability
