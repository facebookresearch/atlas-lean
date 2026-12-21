/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A squared-transport barycenter on the integer grid rounds the mean at each rank.**
Each input histogram consists of the same positive number of equally weighted, ordered
real tickets. Compare a candidate ordered integer histogram to each input by a bijection
of tickets, summing squared displacements across ranks and then across inputs with positive
weights summing to one. One optimal candidate rounds each weighted mean rank to a nearest
integer, with half-integer ties rounded up, and matches equal ranks. All optimal pairs of
candidates and matchings are precisely the nearest-integer choices in nondecreasing order
whose matchings satisfy, on every input: if the input ticket matched to rank $j$ is strictly
smaller than the one matched to rank $l$, then the candidate's ticket at rank $j$ is at most
its ticket at rank $l$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses laws of bit counts. The grid-constrained
squared-transport barycenter formula and its regret decomposition are proved here. -/
theorem count_histogram_grid_barycenter {I : Type*} [Fintype I] (k : ℕ)
    (w : I → ℝ) (pos : ∀ i, 0 < w i) (unit : ∑ i, w i = 1)
    (a : I → Fin (k + 1) → ℝ) (sorted : ∀ i, Monotone (a i)) :
    let m := fun j => ∑ i,w i*a i j; let h := fun j => round (m j)
    let ident := fun _ : I => Equiv.refl (Fin (k+1))
    let cost := fun (c : Fin (k+1) → ℤ) (s : I → Equiv.Perm (Fin (k+1))) =>
      ∑ i,w i*∑ j,((c j:ℝ)-a i (s i j))^2
    Monotone h ∧ ∀ c,Monotone c → ∀ s,cost h ident≤cost c s ∧ (cost h ident=cost c s ↔
      (∀ j,|(c j:ℝ)-m j|=|(h j:ℝ)-m j|) ∧ ∀ i,Monovary (fun j => (c j:ℝ)) (a i ∘ s i)) := by
  classical
  intro m h ident cost
  have mon : Monotone m := fun j l q => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (sorted i q) (pos i).le
  have mono : Monotone h := by
    intro j l q; dsimp only [h]; rw [round_eq,round_eq]
    apply Int.floor_le_floor; linarith only [mon q]
  refine ⟨mono,?_⟩; intro c inc s
  let C := fun j => (c j:ℝ); let H := fun j => (h j:ℝ)
  let P := fun i => (∑ j,C j*a i j)-(∑ j,C j*a i (s i j))
  let Q := fun j => (C j-m j)^2-(H j-m j)^2
  have mi : Monotone C := fun _ _ le => Int.cast_le.mpr (inc le)
  have pn i : 0≤P i := sub_nonneg.mpr
    ((mi.monovary (sorted i)).sum_mul_comp_perm_le_sum_mul (σ := s i))
  have qn j : 0≤Q j := by
    have le := round_le (m j) (c j); rw [abs_sub_comm (m j),abs_sub_comm (m j)] at le
    exact sub_nonneg.mpr ((sq_le_sq).mpr le)
  have pairing : cost c s-cost c ident=2*∑ i,w i*P i := by
    have diff i : (∑ j,(C j-a i (s i j))^2)-(∑ j,(C j-a i j)^2)=2*P i := by
      simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib]
      have perm := Equiv.sum_comp (s i) (fun j => (a i j)^2)
      dsimp only [P]; simp_rw [mul_assoc (2:ℝ),←mul_sum]; linarith only [perm]
    dsimp only [cost,ident]; simp only [Equiv.refl_apply]; rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intro i _
    rw [←mul_sub]; change w i*_=2*(w i*P i); rw [diff]; ring
  have center : cost c ident-cost h ident=∑ j,Q j := by
    dsimp only [cost,ident]; simp only [Equiv.refl_apply]; simp_rw [mul_sum]
    rw [sum_comm,sub_eq_iff_eq_add]
    rw [sum_comm (s := univ) (t := univ) (f := fun i j => w i*((h j:ℝ)-a i j)^2),
      ←sum_add_distrib]
    apply sum_congr rfl; intro j _
    have pt i : w i*(C j-a i j)^2=
        w i*(H j-a i j)^2+((C j)^2-(H j)^2)*w i-2*(C j-H j)*(w i*a i j) := by ring
    change (∑ i,w i*(C j-a i j)^2)=_
    simp_rw [pt,sum_sub_distrib,sum_add_distrib,←mul_sum,unit,mul_one]; dsimp only [Q,m,H]; ring
  have loss := sum_nonneg (s := univ) (fun i _ => mul_nonneg (pos i).le (pn i))
  have quant := sum_nonneg (s := univ) (fun j _ => qn j)
  refine ⟨by linarith only [center,pairing,loss,quant],⟨?_,?_⟩⟩
  · intro eq; have z : (∑ j,Q j)=0 := by linarith only [eq,center,pairing,loss,quant]
    have e : (∑ i,w i*P i)=0 := by linarith only [eq,center,pairing,loss,quant]
    constructor
    · intro j; have id := (sum_eq_zero_iff_of_nonneg (fun j _ => qn j)).mp z j (mem_univ _)
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (sub_eq_zero.mp id)
    · intro i
      have id := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (pos i).le (pn i))).mp e i
        (mem_univ _)
      exact ((mi.monovary (sorted i)).sum_mul_comp_perm_eq_sum_mul_iff (σ := s i)).mp
        (sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_left (pos i).ne')).symm
  · rintro ⟨nearest,order⟩
    have z j : Q j=0 := sub_eq_zero.mpr ((sq_eq_sq_iff_abs_eq_abs _ _).mpr (nearest j))
    have e i : P i=0 := sub_eq_zero.mpr
      (((mi.monovary (sorted i)).sum_mul_comp_perm_eq_sum_mul_iff
        (σ := s i)).mpr (order i)).symm
    simp only [z,e,mul_zero,sum_const_zero] at center pairing; linarith only [center,pairing]

end MathlibExt.Probability
