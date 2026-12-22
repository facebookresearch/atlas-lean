/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Filter Polynomial Finset Set
open scoped Topology BigOperators

/-- **A newly catchable class can hide an arbitrarily small population discovery rate.**
Fix any natural $n$, and a positive reference law on $n+1$ distinct capture probabilities in
$(0,1)$. Conditional on a class, the capture occasions are independent. The reference law is
that of the class after one tagged capture. For every real tolerance $h>0$ there is a population
with positive masses on the reference sites and one further site in $(0,1)$ below them all.
Its single-occasion discovery probability is less than $h$, but its capture-weighted polynomial
averages through degree $n$ are exactly the reference ones. Thus every nonempty capture history
through $n+1$ occasions has the same relative frequency. The new class carries more than
$1-h$ of the original population even while the full tagged law changes by less than $h$ in
summed absolute mass. No class has zero catchability.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent coordinates for a positive
finite law. The simultaneous fixed-grid, tagged-closeness and untagged-concentration
construction is proved here. -/
theorem finite_recapture_discovery_collapse (n : ℕ) (x w : Fin (n + 1) → ℝ)
    (range : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (inj : Function.Injective x)
    (pos : ∀ i, 0 < w i) (unit : ∑ i, w i = 1) (h : ℝ) (ph : 0 < h) :
    ∃ (z b : ℝ) (a : Fin (n + 1) → ℝ),z∈Ioo (0:ℝ) 1 ∧ (∀ i,z<x i) ∧
      0<b ∧ (∀ i,0<a i) ∧ b+∑ i,a i=1 ∧
        let d := b*z+∑ i,a i*x i
        d∈Ioo (0:ℝ) h ∧ 1-h<b ∧ b*z/d+(∑ i,|a i*x i/d-w i|)<h ∧ ∀ f : ℝ[X],f.natDegree≤n →
          (b*z*f.eval z+∑ i,a i*x i*f.eval (x i))/d=∑ i,w i*f.eval (x i) := by
  classical
  let L := fun i => Lagrange.basis univ x i
  have represent (f : ℝ[X]) (hf : f.natDegree≤n) (z : ℝ) :
      (∑ i,(L i).eval z*f.eval (x i))=f.eval z := by
    have deg : f.degree<(univ : Finset (Fin (n + 1))).card := by
      simp only [card_univ,Fintype.card_fin]
      exact (degree_le_natDegree.trans_lt (by exact_mod_cast (show f.natDegree<n+1 by omega)))
    have eq := congrArg (eval z) (Lagrange.eq_interpolate inj.injOn deg)
    simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,mul_comm] using eq.symm
  let Q := fun (t : ℝ) i => w i-t*(L i).eval (t^2)
  have close : ∀ᶠ t : ℝ in 𝓝 0,∀ i,0<Q t i ∧ t^2<x i := by
    apply Filter.eventually_all.mpr; intro i
    have c : Continuous (fun t : ℝ => Q t i) := by dsimp only [Q]; fun_prop
    have first : ∀ᶠ t in 𝓝 (0:ℝ),0<Q t i := c.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by simpa [Q] using pos i))
    have second : Continuous (fun t : ℝ => t^2) := by fun_prop
    exact first.and (second.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using
      (range i).1)))
  have near : ∀ᶠ t : ℝ in 𝓝 0,t*(∑ i,Q t i/x i)<h := by
    have c : Continuous (fun t : ℝ => t*∑ i,Q t i/x i) := by dsimp only [Q]; fun_prop
    exact c.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using ph))
  have near' : ∀ᶠ t : ℝ in 𝓝 0,t+(∑ i,|Q t i-w i|)<h := by
    have c : Continuous (fun t : ℝ => t+∑ i,|Q t i-w i|) := by dsimp only [Q]; fun_prop
    exact c.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [Q] using ph))
  obtain ⟨eps,pe,ball⟩ := Metric.eventually_nhds_iff.mp (close.and (near.and near'))
  let t := min (min eps h) 1/2
  have pt : 0<t := by dsimp only [t]; positivity
  have le1 : t<1 := by dsimp only [t]; linarith only [min_le_right (min eps h) (1:ℝ)]
  have less (j : ℝ) (e : min (min eps h) 1≤j) : t<j := by dsimp only [t] at *; linarith only [pt,e]
  have data := ball (y := t) (show dist t 0<eps by
    rw [Real.dist_eq,sub_zero,abs_of_pos pt]
    exact less _ ((min_le_left ..).trans (min_le_left ..)))
  have ok := data.1
  have th := less h ((min_le_left ..).trans (min_le_right ..))
  have all (f : ℝ[X]) (hf : f.natDegree≤n) :
      t*f.eval (t^2)+∑ i,Q t i*f.eval (x i)=∑ i,w i*f.eval (x i) := by
    dsimp only [Q]; simp_rw [sub_mul,mul_assoc]; rw [sum_sub_distrib,←mul_sum,represent _ hf]; ring
  have norm : t+∑ i,Q t i=1 := by simpa [unit] using all 1 (by simp)
  let Z := 1/t+∑ i,Q t i/x i
  have mass : 0<∑ i,Q t i/x i := sum_pos (fun i _ => div_pos (ok i).1 (range i).1) univ_nonempty
  have pZ : 0<Z := add_pos (one_div_pos.mpr pt) mass
  let b := (1/t)/Z; let a := fun i => (Q t i/x i)/Z
  have ea i : a i*x i=Q t i/Z := by dsimp only [a]; field_simp [(range i).1.ne',pZ.ne']
  have eb : b*t^2=t/Z := by dsimp only [b]; field_simp [pt.ne',pZ.ne']
  refine ⟨t^2,b,a,⟨sq_pos_of_pos pt,by nlinarith only [mul_lt_mul_of_pos_right le1 pt,le1]⟩,
    fun i => (ok i).2,div_pos (one_div_pos.mpr pt) pZ,fun i => div_pos (div_pos (ok i).1
      (range i).1) pZ,?_,?_⟩
  · dsimp only [a,b]; rw [←sum_div,←add_div,div_self pZ.ne']
  · intro d; have ed : d=1/Z := by
      dsimp only [d]; simp_rw [ea]; rw [eb,←sum_div,←add_div,norm]
    have small : 1/Z<t := by
      apply (div_lt_iff₀ pZ).mpr; dsimp only [Z]; rw [mul_add,mul_one_div_cancel pt.ne']
      linarith only [mul_pos pt mass]
    rw [ed]; refine ⟨⟨one_div_pos.mpr pZ,small.trans th⟩,?_,?_,?_⟩
    · have sum : b+(∑ i,Q t i/x i)*(1/Z)=1 := by
        dsimp only [b]; rw [mul_one_div,←add_div,div_self pZ.ne']
      have loss := mul_lt_mul_of_pos_left small mass
      linarith only [sum,loss,data.2.1,mul_comm t (∑ i,Q t i/x i)]
    · rw [eb]; simp_rw [ea]; simp only [div_div_div_cancel_right₀ pZ.ne',div_one]; exact data.2.2
    · intro f hf; simp_rw [ea]; rw [eb]
      have undo i : Q t i/Z*f.eval (x i)=(Q t i*f.eval (x i))/Z := by ring
      simp_rw [undo]; rw [←sum_div,show t/Z*f.eval (t^2)=(t*f.eval (t^2))/Z by ring,
        ←add_div,all f hf]; field_simp

end MathlibExt.Probability
