/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Filter Set
open scoped BigOperators Topology

/-- **The leading small-noise response gives the distance and mass of the nearest support shell.**
Take a nonnegative, nonzero cube table and a fixed observation site. At error odds $t\ge0$,
correlation is $(1-t)/(1+t)$. Multiplying the response by $(1+t)^n$ gives a polynomial
with shell masses as coefficients. If $d$ is the nearest distance to a positive entry,
dividing the response by $t^d$ tends at zero from the right to the strictly positive mass
at distance $d$. All coefficients below $d$ vanish.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.28(c–d), p. 137, asks about the Hamming-weight generating
function for a noise transition to one point. For a nonnegative nonzero table, the first nonzero
order and the rescaled limit of its noisy response at an arbitrary site are proved here. -/
theorem cube_noise_support_shell_order {n : ℕ} (f : BoolCube n → ℝ) (nn : ∀ x, 0 ≤ f x)
    (nz : ∃ x, 0 < f x) (z : BoolCube n) :
    let H := fun k : ℕ => ∑ y : BoolCube n with hammingDist z y=k, f y
    let Q := fun t : ℝ => boolNoiseOp ((1-t)/(1+t)) f z
    (∀ t,0≤t → (1+t)^n*Q t=∑ k∈range (n+1),H k*t^k) ∧
      ∃ d : ℕ,IsLeast {k | ∃ y,0<f y ∧ hammingDist z y=k} d ∧ 0<H d ∧
        (∀ k,k<d → H k=0) ∧ Tendsto (fun t => Q t/t^d) (𝓝[>] 0) (𝓝 (H d)) := by
  classical
  intro H Q
  have term (t : ℝ) (ht : 0≤t) y :
      (1+t)^n*(∏ i,(1+(1-t)/(1+t)*cubeVal (z i)*cubeVal (y i))/2)=t^(hammingDist z y) := by
    have bit i : (1+t)*((1+(1-t)/(1+t)*cubeVal (z i)*cubeVal (y i))/2)=
        if z i≠y i then t else 1 := by
      cases z i <;> cases y i <;> simp <;> field_simp <;> ring
    rw [←show (∏ _ : Fin n,(1+t))=(1+t)^n by simp,←prod_mul_distrib]; simp_rw [bit]
    simp [prod_ite,hammingDist]
  have point t (ht : 0≤t) : (1+t)^n*Q t=∑ y,f y*t^hammingDist z y := by
    dsimp only [Q,boolNoiseOp]; rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [←mul_assoc,term t ht,mul_comm]
  have g t : (∑ y,f y*t^hammingDist z y)=∑ k∈range (n+1),H k*t^k := by
    dsimp only [H]; simp_rw [sum_mul,sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro y _
    have le : hammingDist z y≤n := by simpa using hammingDist_le_card_fintype (x := z) (y := y)
    simp [Nat.lt_succ_of_le le]
  let S := univ.filter fun y => 0<f y
  obtain ⟨y,hy,miny⟩ := exists_min_image S (hammingDist z) (by
    obtain ⟨x,hx⟩ := nz; exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  let d := hammingDist z y
  have low x (px : 0<f x) : d≤hammingDist z x := miny x (mem_filter.mpr ⟨mem_univ _,px⟩)
  have fy := (mem_filter.mp hy).2
  refine ⟨fun t ht => (point t ht).trans (g t),d,⟨⟨y,fy,rfl⟩,?_⟩,?_,?_,?_⟩
  · rintro k ⟨x,px,rfl⟩; exact low x px
  · exact sum_pos' (fun x _ => nn x) ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩,fy⟩
  · intro k hk; apply sum_eq_zero; intro x hx; apply le_antisymm _ (nn _)
    by_contra! pos; exact hk.not_ge ((mem_filter.mp hx).2 ▸ low x pos)
  · let P := fun t : ℝ => ∑ x,f x*t^(hammingDist z x-d)
    have poly : Continuous P := by dsimp [P]; fun_prop
    have eq t (ht : 0<t) : Q t/t^d=P t/(1+t)^n := by
      have mult x : f x*t^hammingDist z x=t^d*(f x*t^(hammingDist z x-d)) := by
        by_cases zero : f x=0
        · simp [zero]
        · rw [mul_left_comm,←pow_add,
            Nat.add_sub_of_le (low x (lt_of_le_of_ne (nn _) (Ne.symm zero)))]
      have h := point t ht.le; simp_rw [mult,←mul_sum] at h
      apply (div_eq_div_iff (pow_ne_zero _ ht.ne') (by positivity)).mpr; linear_combination h
    have lim : Tendsto (fun t => P t/(1+t)^n) (𝓝[>] 0) (𝓝 (P 0/(1+0)^n)) :=
      (poly.continuousAt.div (by fun_prop) (by simp)).tendsto.mono_left nhdsWithin_le_nhds
    have c x : f x*0^(hammingDist z x-d)=if hammingDist z x=d then f x else 0 := by
      by_cases zero : f x=0
      · simp [zero]
      · have le := low x (lt_of_le_of_ne (nn _) (Ne.symm zero)); by_cases e : hammingDist z x=d
        · simp [e]
        · simp [zero_pow (by omega : hammingDist z x-d≠0),e]
    have p0 : P 0=H d := by dsimp only [P,H]; simp_rw [c]; rw [←sum_filter]
    simp only [p0,add_zero,one_pow,div_one] at lim
    exact lim.congr' (eventually_nhdsWithin_of_forall fun t ht => (eq t ht).symm)

end BooleanCube
