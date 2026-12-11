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

/-- **The pointwise cube Bochner deficit is the sum of its off-diagonal Hessian squares.**
For the generator with coordinate flip rates $1/2$, the iterated gradient energy minus
the gradient energy is one sixteenth of the sum of squared mixed differences over ordered
pairs of distinct coordinates. Equality at an input requires and suffices that every one
of those differences vanish there.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.37, p. 51, gives the cube Laplacian as a sum of coordinate
flip differences. For the Markov generator with the opposite sign, the pointwise iterated
carré-du-champ identity, its nonnegative off-diagonal remainder and the pointwise equality
criterion are proved here, not stated by the proposition. -/
theorem cube_bochner_remainder {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) :
    let D := fun (h : BoolCube n → ℝ) i z => h (flipCoord z i)-h z
    let L := fun h z => (∑ i,D h i z)/2
    let G := fun h g z => (∑ i,D h i z*D g i z)/4
    let H := fun i j => D (D f i) j x
    let G₂ := L (G f f) x/2-G f (L f) x
    G₂=G f f x+(∑ i,∑ j with j≠i,H i j^2)/16 ∧ G f f x≤G₂ ∧
      (G₂=G f f x ↔ ∀ i j,i≠j → H i j=0) := by
  classical
  intro D L G H G₂
  have comm (z : BoolCube n) i j : flipCoord (flipCoord z i) j=flipCoord (flipCoord z j) i := by
    by_cases eq : i=j
    · rw [eq]
    · funext k; by_cases l : k=i <;> by_cases r : k=j <;> simp_all
  have diff i : D (L f) i x=(∑ j,H i j)/2 := by
    dsimp only [D,L,H]; rw [←sub_div,←sum_sub_distrib]; congr 1; apply sum_congr rfl
    intro j _; rw [comm x i j]; ring
  have dg j : D (G f f) j x=(∑ i,((D f i (flipCoord x j))^2-(D f i x)^2))/4 := by
    dsimp only [G,D]; rw [←sub_div,←sum_sub_distrib]; simp [sq]
  have full : G₂=(∑ i,∑ j,H i j^2)/16 := by
    dsimp only [G₂,L]; simp_rw [dg,←sum_div]; change _ - (∑ i,D f i x*D (L f) i x)/4=_
    simp_rw [diff,mul_div_assoc',mul_sum,←sum_div]
    rw [sum_comm (f := fun j i => (D f i (flipCoord x j))^2-(D f i x)^2)]
    have scalar i j : (D f i (flipCoord x j))^2-(D f i x)^2=
        H i j^2+2*(D f i x*H i j) := by dsimp only [H,D]; ring
    simp_rw [scalar,sum_add_distrib,←mul_sum]; ring
  have diag i : H i i^2=4*(D f i x)^2 := by
    dsimp only [H,D]; rw [show flipCoord (flipCoord x i) i=x from flipCoord_involutive i x]; ring
  have decomp : (∑ i,∑ j,H i j^2)=4*(∑ i,(D f i x)^2)+(∑ i,∑ j with j≠i,H i j^2) := by
    rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _
    rw [←sum_erase_add _ _ (mem_univ i),diag,add_comm]; congr 1
    apply sum_congr ?_ (fun _ _ => rfl); ext; simp
  have identity : G₂=G f f x+(∑ i,∑ j with j≠i,H i j^2)/16 := by
    rw [full,decomp]; dsimp only [G]; simp_rw [←sq]; ring
  have pos i : 0≤∑ j with j≠i,H i j^2 := sum_nonneg fun _ _ => sq_nonneg _
  have nonneg := sum_nonneg (s := univ) (fun i _ => pos i)
  refine ⟨identity,by linarith only [identity,nonneg],?_⟩; constructor
  · intro eq; have zero : (∑ i,∑ j with j≠i,H i j^2)=0 := by linarith only [eq,identity]
    intro i j ne; have row := (sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp zero i (mem_univ _)
    have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp row j (by simp [Ne.symm ne])
    exact sq_eq_zero_iff.mp z
  · intro zero
    have row i : (∑ j with j≠i,H i j^2)=0 := sum_eq_zero fun j h => by
      rw [zero i j (Ne.symm (mem_filter.mp h).2)]; norm_num
    rw [identity]; simp [row]

end BooleanCube
