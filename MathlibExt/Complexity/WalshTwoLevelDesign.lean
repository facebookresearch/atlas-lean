/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Two retention settings uniquely maximize information for a pair of doubled Walsh levels.**
Suppose only the energies at levels $k>0$ and $2k$ are unknown, and the measurement
variance is constant. A retention with $x=r^k$ contributes features $(x,x^2)$ to the
linear observation model. For an arbitrary finite design on $0\le x\le1$, the best
information determinant is $1/64$. Equality requires all its positive mass on $1/2$
and $1$, divided equally. The scalar is the transformed retention, not $r$ itself.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, writes stability as a polynomial of the retention
parameter. The determinant-optimal two-level observation design is proved here. -/
theorem walsh_two_level_design {I : Type*} [Fintype I] (w x : I → ℝ) (pw : ∀ i, 0 < w i)
    (unit : ∑ i, w i = 1) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    let M := fun j : ℕ => ∑ i,w i*(x i)^j
    let det := M 2*M 4-(M 3)^2
    det≤1/64 ∧ (det=1/64 ↔ (∀ i,x i=1/2 ∨ x i=1) ∧ (∑ i,w i*(if x i=1 then 1 else 0))=1/2) := by
  classical
  intro M det
  let A := fun u : ℝ => 4*u*(1-u); let B := fun u : ℝ => u*(2*u-1)
  let U := ∑ i,w i*(A (x i))^2; let V := ∑ i,w i*(B (x i))^2
  let Z := ∑ i,w i*A (x i)*B (x i)
  have expand (a b c : ℝ) : (∑ i,w i*(a*(x i)^2+b*(x i)^3+c*(x i)^4))=a*M 2+b*M 3+c*M 4 := by
    dsimp only [M]; rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have eqU : U=16*M 2+(-32)*M 3+16*M 4 := by
    rw [←expand]; apply sum_congr rfl; intro i _; dsimp only [A]; ring
  have eqV : V=1*M 2+(-4)*M 3+4*M 4 := by
    rw [←expand]; apply sum_congr rfl; intro i _; dsimp only [B]; ring
  have eqZ : Z=(-4)*M 2+12*M 3+(-8)*M 4 := by
    rw [←expand]; apply sum_congr rfl; intro i _; dsimp only [A,B]; ring
  have id : 16*det=U*V-Z^2 := by rw [eqU,eqV,eqZ]; dsimp only [det]; ring
  let G := fun u : ℝ => (1-u)*(2*u-1)^2*(5*u+1)
  have gap u : 1-(A u)^2-(B u)^2=G u := by dsimp [G,A,B]; ring
  have sumG : ∑ i,w i*G (x i)=1-U-V := by
    simp_rw [←gap,mul_sub,mul_one]; rw [sum_sub_distrib,sum_sub_distrib,unit]
  have gn i : 0≤w i*G (x i) := by
    dsimp only [G]; have nn := (hx i).1; have le := sub_nonneg.mpr (hx i).2; have p := pw i
    positivity
  have nn : 0≤U+V := add_nonneg (sum_nonneg fun i _ => mul_nonneg (pw i).le (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (pw i).le (sq_nonneg _))
  have le : U+V≤1 := by have g := sum_nonneg (s := univ) fun i _ => gn i; linarith only [sumG,g]
  have pp : 0<1+(U+V) := by linarith only [nn]
  have bound : det≤1/64 := by
    nlinarith only [id,sq_nonneg (U-V),sq_nonneg Z,mul_nonneg (sub_nonneg.mpr le) pp.le]
  have eval (h : ∀ i,x i=1/2 ∨ x i=1) : V=∑ i,w i*(if x i=1 then 1 else 0) := by
    apply sum_congr rfl; intro i _; rcases h i with e|e <;> rw [e] <;> norm_num [B]
  refine ⟨bound,⟨?_,?_⟩⟩
  · intro eq; have full : U+V=1 := by
      by_contra! ne; have low := lt_of_le_of_ne le ne
      nlinarith only [eq,id,sq_nonneg (U-V),sq_nonneg Z,mul_pos (sub_pos.mpr low) pp]
    have squares : (U-V)^2≤0 := by
      nlinarith only [id,eq,sq_nonneg Z,congrArg (fun x : ℝ => x^2) full]
    have same : U=V := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm squares (sq_nonneg _)))
    have supp i : x i=1/2 ∨ x i=1 := by
      have all := single_le_sum (f := fun i => w i*G (x i)) (fun j _ => gn j) (mem_univ i)
      have zero : w i*G (x i)=0 := le_antisymm (by linarith only [all,sumG,full]) (gn i)
      dsimp only [G] at zero; have xi := (hx i).1
      rcases mul_eq_zero.mp zero with a|b
      · exact ((pw i).ne' a).elim
      · rcases mul_eq_zero.mp b with l|r
        · rcases mul_eq_zero.mp l with s|t
          · exact Or.inr (by linarith only [s])
          · exact Or.inl (by have e := sq_eq_zero_iff.mp t; linarith only [e])
        · linarith only [r,xi]
    refine ⟨supp,?_⟩; rw [←eval supp]; linarith only [full,same]
  · rintro ⟨s,e⟩; have v := (eval s).trans e
    have z : Z=0 := by
      apply sum_eq_zero; intro i hi; rcases s i with r|r <;> rw [r] <;> norm_num [A,B]
    have g : ∑ i,w i*G (x i)=0 := by
      apply sum_eq_zero; intro i hi; rcases s i with r|r <;> rw [r] <;> norm_num [G]
    rw [z,v] at id; nlinarith only [sumG,g,id,v]

end MathlibExt.Probability
