/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubicTwentyNine

@[expose] public local instance prime29 : Fact (Nat.Prime 29) := ⟨by decide⟩
private abbrev F := ZMod 29
/-- The quadratic character, extended by zero at zero. -/
@[expose] public def chi (x : ZMod 29) : ℤ := quadraticChar (ZMod 29) x
/-- Correlation for three translates of the quadratic character. -/
@[expose] public def corr (u v w : ZMod 29) : ℤ := ∑ x : ZMod 29, chi ((x-u)*(x-v)*(x-w))
/-- The cubic correlation in the normalization with roots zero and one. -/
@[expose] public def T (l : ZMod 29) : ℤ := corr 0 1 l
private def tab (x : F) : ℤ := if x=0 then 0 else if x^14=1 then 1 else -1
private lemma tabChi (x : F) : chi x=tab x := by revert x; decide +kernel
private lemma affine (u d : F) (hd : d ≠ 0) (f : F → ℤ) : (∑ x, f (u+d*x))=∑ x,f x := by
  let e : F ≃ F := {toFun := fun x => u+d*x,invFun := fun y => (y-u)/d,
                     left_inv := fun x => by field_simp; ring,
                     right_inv := fun y => by field_simp; ring}
  exact e.sum_comp f
private lemma standard (u v w : F) (ne : v ≠ u) :
    corr u v w=chi (v-u)*T ((w-u)/(v-u)) := by
  let d := v-u; have nd : d≠0 := sub_ne_zero.mpr ne
  have h : chi (d^3)=chi d := by rw [show d^3=d^2*d by ring]; exact (by
    simp [chi,map_mul,quadraticChar_sq_one' nd])
  rw [corr,←affine u d nd,T,corr,Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
  have eq : (u+d*x-u)*(u+d*x-v)*(u+d*x-w)=d^3*((x-0)*(x-1)*(x-(w-u)/d)) := by
    dsimp [d] at nd ⊢; field_simp; ring
  rw [eq,show ∀ a b : F,chi (a*b)=chi a*chi b from fun a b => map_mul (quadraticChar F) a b,h]
private lemma repeatPair (u w : F) : corr u u w= -chi (u-w) := by
  rw [corr,←affine u 1 one_ne_zero]; simp only [one_mul,add_sub_cancel_left]
  have H : ∀ d : F, (∑ x : F,tab (x*x*(x+d)))= -tab d := by decide +kernel
  simpa only [tabChi,show ∀ x : F,u+x-w=x+(u-w) by intro x; ring] using H (u-w)
private def orb (l : F) : Finset F := {l,1-l,l⁻¹,(1-l)⁻¹,l/(l-1),(l-1)/l}
private def reps : Fin 5 → F := ![2,3,4,5,9]
private def mom (n : ℕ) : ℤ := ∑ x : F,(∑ i ∈ Finset.range n, chi (x+i))^3
private lemma expand (n : ℕ) : mom n=∑ i ∈ Finset.range n,∑ j ∈ Finset.range n,
    ∑ k ∈ Finset.range n,corr (-(i:F)) (-(j:F)) (-(k:F)) := by
  unfold mom corr; simp only [sub_neg_eq_add,chi,map_mul]
  simp only [pow_succ,pow_zero,one_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro x _; ring
private lemma orbitData : (∀ x : F,x≠0 → x≠1 → ∃! i,x ∈ orb (reps i)) ∧
    (∀ i,(orb (reps i)).card=(![3,6,6,6,6]:Fin 5 → ℕ) i) := by unfold ExistsUnique; decide +kernel
private def smallT (l : F) := ∑ x : F,tab (x*(x-1)*(x-l))
private lemma smallEq (l : F) : T l=smallT l := by simp only [T,corr,tabChi,smallT,sub_zero]
private lemma transform : ∀ l : F,l≠0 → l≠1 → T (1-l)=T l ∧ T l⁻¹=chi l*T l := by
  simp only [smallEq,tabChi]; decide +kernel


/-- **Cubic Legendre correlations and short-sum third moments modulo 29.**
Use the quadratic character modulo 29, with value zero at zero. Denote the sum of its values
on (x−u)(x−v)(x−w) by C(u,v,w), and put T(λ)=C(0,1,λ). If u differs from v, translation and
scaling give C(u,v,w)=χ(v−u)T((w−u)/(v−u)); a repeated first root gives −χ(u−w), including
zero when all three coincide. The transformations λ↦1−λ and λ↦1/λ preserve T or multiply it
by χ(λ), respectively. On the residues other than zero and one their five orbits have sizes
3, 6, 6, 6, 6, with values 10, −2, −6, 2, −6 at representatives 2, 3, 4, 5, 9.
Expanding the cube of each consecutive short sum and summing over all starting residues gives
third moments 54, 0, −30 and −306 for lengths 3, 5, 7 and 10.

Source: Noam Elkies, *Incomplete character sums I*, [equation (12), p. 7](https://people.math.harvard.edu/~elkies/M229.20/short.pdf#page=7).
The orbit table and moments are finite computations here; no distributional limit is asserted. -/
public theorem
    _root_.MetaMathlibExt.cubic_legendre_correlations_and_short_sum_third_moments_modulo_29 :
    let O (l : ZMod 29) : Finset (ZMod 29) := {l,1-l,l⁻¹,(1-l)⁻¹,l/(l-1),(l-1)/l}
    let r : Fin 5 → ZMod 29 := ![2,3,4,5,9]
    let M (n : ℕ) := ∑ x : ZMod 29,(∑ i ∈ Finset.range n,chi (x+i))^3
    (∀ u v w, v≠u → corr u v w=chi (v-u)*T ((w-u)/(v-u))) ∧ (∀ u w,corr u u w= -chi (u-w)) ∧
    (∀ l,l≠0 → l≠1 → T (1-l)=T l ∧ T l⁻¹=chi l*T l) ∧
    (∀ x : ZMod 29,x≠0 → x≠1 → ∃! i,x ∈ O (r i)) ∧
    (∀ i,(O (r i)).card=(![3,6,6,6,6]:Fin 5 → ℕ) i) ∧ (∀ i,T (r i)=![10,-2,-6,2,-6] i) ∧
    (∀ n,M n=∑ i ∈ Finset.range n,∑ j ∈ Finset.range n,∑ k ∈ Finset.range n,
      corr (-(i:ZMod 29)) (-(j:ZMod 29)) (-(k:ZMod 29))) ∧
    M 3=54 ∧ M 5=0 ∧ M 7= -30 ∧ M 10= -306 := by
  refine ⟨standard,repeatPair,transform,orbitData.1,orbitData.2,?_,expand,?_⟩
  · simp only [smallEq]; decide +kernel
  · simp only [tabChi]; decide +kernel

end CubicTwentyNine
end MetaMathlibExt
