/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **One least-cost bit flip gives an optimal Hamming prediction with prescribed parity.**
On a positive-dimensional cube take any probability law, nonnegative coordinate costs and
a specified output parity. The unconstrained prediction uses each marginal majority sign,
choosing plus at a tie. If it has the required parity there is no extra risk. Otherwise the
exact extra expected weighted Hamming loss is the smallest cost times absolute marginal
mean, attained by reversing a minimizing bit. No independence of the bits is required.
Writing $m_i$ for the marginal sign mean and $z$ for the majority prediction, the expected weighted
loss $R(z)$ is nonnegative, and for every prediction $y$ the excess $R(y)-R(z)$ is the sum of
$w_i|m_i|$ over the coordinates where $y$ differs from $z$. The source discusses ordinary Hamming
distance on the sign cube; this identity, the optimal weighted Hamming decision under a prescribed
total sign and the exact cost of correcting the coordinatewise majority decision are derived here.

Source: [R. O'Donnell, *Analysis of Boolean Functions* (Exercise 2.53, p. 65)][odonnell2021boolean].
-/
theorem parity_constrained_hamming_median {n : ℕ} (hn : 0 < n) (p : BoolCube n → ℝ)
    (hp : ∀ x, 0 ≤ p x) (mass : (∑ x, p x) = 1) (w : Fin n → ℝ) (cost : ∀ i, 0 ≤ w i) (e : Bool) :
    let m := fun i => ∑ x,p x*cubeVal (x i)
    let z := fun i => decide (0≤m i)
    let R := fun y : BoolCube n => ∑ x,p x*(∑ i,if y i=x i then 0 else w i)
    let D := fun i => w i*|m i|
    let good := fun y : BoolCube n => cubeChi n univ y=cubeVal e
    (0≤R z) ∧ (∀ y,R y=R z+∑ i : Fin n with y i≠z i,D i) ∧
      ∃ i : Fin n, (∀ j,D i≤D j) ∧
        IsLeast {r : ℝ | ∃ y,good y ∧ R y=r} (R z+(if good z then 0 else D i)) := by
  classical
  intro m z R D good
  have term i (y : BoolCube n) x : p x*(if y i=x i then 0 else w i)=
      (w i/2)*(p x-cubeVal (y i)*(p x*cubeVal (x i))) := by
    cases y i <;> cases x i <;> norm_num <;> ring
  have expand y : R y=∑ i,(w i/2)*(1-cubeVal (y i)*m i) := by
    dsimp only [R]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    simp_rw [term i y,←mul_sum,sum_sub_distrib,mass,←mul_sum]; rfl
  have marginal i (y : BoolCube n) : (w i/2)*(1-cubeVal (y i)*m i)-
      (w i/2)*(1-cubeVal (z i)*m i)=if y i≠z i then D i else 0 := by
    dsimp only [z,D]; by_cases h : 0≤m i <;> cases a : y i <;>
      simp [h,abs_of_nonneg,abs_of_neg,lt_of_not_ge] <;> ring
  have gap y : R y=R z+∑ i : Fin n with y i≠z i,D i := by
    apply (sub_eq_iff_eq_add').mp; rw [expand,expand,←sum_sub_distrib]
    simp_rw [marginal]; rw [←sum_filter]
  have nn i : 0≤D i := mul_nonneg (cost i) (abs_nonneg _)
  have inst : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,_,mi⟩ := exists_min_image univ D univ_nonempty
  have base : 0≤R z := sum_nonneg fun x _ => mul_nonneg (hp x)
    (sum_nonneg fun j _ => by split_ifs <;> first | exact le_rfl | exact cost j)
  refine ⟨base,gap,i,fun j => mi j (mem_univ _),?_⟩
  by_cases ok : good z
  · rw [ite_eq_left ok,add_zero]
    exact ⟨⟨z,ok,rfl⟩,fun r ⟨y,hy,eq⟩ =>
      eq ▸ (gap y ▸ le_add_of_nonneg_right (sum_nonneg fun j _ => nn j))⟩
  · rw [ite_eq_right ok]; let y := flipCoord z i
    have wins : good y := by
      change cubeChi n univ (flipCoord z i)=cubeVal e
      rw [cubeChi_flipCoord,ite_eq_left (mem_univ _)]
      have v := cubeChi_mul_self n univ z; change cubeChi n univ z≠cubeVal e at ok
      rcases mul_self_eq_one_iff.mp v with plus|minus
      · cases e <;> norm_num [plus] at *
      · cases e <;> norm_num [minus] at *
    have setEq : univ.filter (fun j => y j≠z j)={i} := by
      ext j; by_cases eq : j=i
      · subst j; simp [y]
      · simp [y,eq]
    refine ⟨⟨y,wins,by rw [gap,setEq,sum_singleton]⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩; rw [gap v]; apply add_le_add_right
    have ne : v≠z := fun eq => ok (eq ▸ hv)
    obtain ⟨j,neq⟩ := Function.ne_iff.mp ne
    exact (mi j (mem_univ _)).trans
      (single_le_sum (fun j _ => nn j) (mem_filter.mpr ⟨mem_univ _,neq⟩))

end BooleanCube
