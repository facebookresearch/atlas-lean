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

/-- **The least collision energy at prescribed cell masses is attained by flattening each cell.**
Partition the cube into nonempty labeled cells of uniform probabilities $v_j$ and prescribe
masses $m_j\ge0$ summing to one. The flat density $m_j/v_j$ on cell $j$ has energy
$\sum_j m_j^2/v_j$. Every feasible score has excess energy equal to its mean square distance
from that density, so the optimizer is unique even if some masses are zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.24, p. 38, asks for the collision-energy lower bound for a
density supported on one set and gives the uniform density as an equality example. The exact
minimum under a whole partition of prescribed masses, and its squared-error gap and uniqueness,
are proved here. -/
theorem prescribed_cell_mass_energy {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cell : BoolCube n → ι) (onto : Function.Surjective cell) (m : ι → ℝ) (nn : ∀ j, 0 ≤ m j)
    (unit : ∑ j, m j = 1) :
    let C := fun j => univ.filter fun x => cell x=j
    let K := (2:ℝ)^n
    let v := fun j => ((C j).card:ℝ)/K
    let flat := fun x => m (cell x)/v (cell x)
    let fits := fun f : BoolCube n → ℝ => ∀ j,(∑ x∈C j,f x)/K=m j
    let E := fun f : BoolCube n → ℝ => 𝔼 x,f x^2
    (∀ x,0 ≤ flat x) ∧ (𝔼 x,flat x)=1 ∧ fits flat ∧ E flat=(∑ j,m j^2/v j) ∧
      ∀ f,fits f → E f-E flat=E (fun x => f x-flat x) ∧ E flat ≤ E f ∧ (E f=E flat ↔ f=flat) := by
  classical
  intro C K v flat fits E
  have kp : 0<K := by dsimp [K]; positivity
  have vp j : 0<v j := by
    obtain ⟨x,h⟩ := onto j; apply div_pos _ kp
    exact_mod_cast card_pos.mpr (show (C j).Nonempty from ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have group (f : BoolCube n → ℝ) : (𝔼 x,f x)=∑ j,(∑ x∈C j,f x)/K := by
    rw [expect_eq_sum_div_two_pow,←sum_div]; congr 1
    exact (sum_fiberwise_of_maps_to (fun x (_ : x∈univ) => mem_univ (cell x)) _).symm
  have val j x (hx : x∈C j) : flat x=m j/v j := by dsimp [flat]; rw [(mem_filter.mp hx).2]
  have ff : fits flat := by
    intro j; rw [sum_congr rfl (fun x hx => val j x hx),sum_const,nsmul_eq_mul]
    have e : ((C j).card:ℝ)=v j*K := (div_mul_cancel₀ _ kp.ne').symm
    rw [e]; field_simp [(vp j).ne']
  have cross f (fit : fits f) : (𝔼 x,f x*flat x)=∑ j,m j^2/v j := by
    rw [group]; apply sum_congr rfl; intro j _
    rw [sum_congr rfl (fun x hx => congrArg (f x * ·) (val j x hx)),←sum_mul]
    have h := fit j; field_simp [kp.ne'] at h; rw [h]; field_simp
  have energy : E flat=∑ j,m j^2/v j := by simpa only [E,sq] using cross flat ff
  have normalized : (𝔼 x,flat x)=1 := by
    rw [group]; exact (sum_congr rfl fun j _ => ff j).trans unit
  refine ⟨fun x => div_nonneg (nn _) (vp _).le,normalized,ff,energy,?_⟩
  intro f fit; have gap : E f-E flat=E (fun x => f x-flat x) := by
    dsimp only [E]
    simp_rw [sub_sq,expect_add_distrib,expect_sub_distrib,mul_assoc,←mul_expect,cross f fit]
    change _-E flat=_+E flat; rw [energy]; ring
  have pos := expect_nonneg (s := univ) (fun x _ => sq_nonneg (f x-flat x))
  refine ⟨gap,by linarith only [gap,pos],⟨?_,fun h => by rw [h]⟩⟩
  intro h
  have z : (𝔼 x,(f x-flat x)^2)=0 := by change E (fun x => f x-flat x)=0; rw [←gap,h,sub_self]
  rw [Finset.expect_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at z
  exact funext fun x => sub_eq_zero.mp (sq_eq_zero_iff.mp (z x (mem_univ _)))

end BooleanCube
