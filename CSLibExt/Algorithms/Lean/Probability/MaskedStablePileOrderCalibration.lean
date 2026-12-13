/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Recovering a stable partition behind a masked order counter -/

@[expose] public section
namespace PileOdds

/-- **The masked charge for an earlier tag falling behind a later one.**
An earlier tag reverses order exactly when its independent coin assigns it high
and the later coin assigns it low. A common gain and background mask the chance.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random choices. The
stable-partition readings are local. Defined here. -/
def charge {I : Type*} (p : I → ℚ) (g b : ℚ) (i j : I) := b+g*p i*(1-p j)

/-- **Two separated contrasts and interior variation identify the entire masked order panel.**
The probabilities lie strictly between zero and one, and each fitted gain is
positive. The four straddling indices and the two interior indices need not be
disjoint. Only cells in which the first tag originally precedes the second are
read: neither reversed pairs nor the diagonal are supplied.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies randomized
computation. The masked triangular-panel inverse is local. Proved here. -/
theorem recover {I : Type*} [LinearOrder I] (lo hi : I) (ends : ∀ i, lo ≤ i ∧ i ≤ hi)
    (p P : I → ℚ) (g b G B : ℚ) (gain : 0 < g ∧ 0 < G)
    (physical : ∀ i, 0 < p i ∧ p i < 1 ∧ 0 < P i ∧ P i < 1)
    (cross : ∃ a c d f : I, a < c ∧ c < d ∧ d < f ∧ p a ≠ p c ∧ p d ≠ p f)
    (inside : ∃ j k : I, lo < j ∧ j < hi ∧ lo < k ∧ k < hi ∧ p j ≠ p k)
    (match' : ∀ i j, i < j → charge p g b i j = charge P G B i j) : b = B ∧ g = G ∧ p = P := by
  obtain ⟨a,c,d,f,ac,cd,df,ne₁,ne₂⟩:=cross
  obtain ⟨j,k,lj,jh,lk,kh,diff⟩:=inside
  have clear i t (it : i<t) : g*p i*(1-p t)+(b-B)=G*P i*(1-P t) := by
    have h:=match' i t it; dsimp [charge] at h; linarith
  have minor : (g*p a*(1-p d)+(b-B))*(g*p c*(1-p f)+(b-B))=
      (g*p a*(1-p f)+(b-B))*(g*p c*(1-p d)+(b-B)) := by
    rw [clear _ _ (ac.trans cd),clear _ _ (cd.trans df),clear _ _ ((ac.trans cd).trans df),
      clear _ _ cd]; ring
  have zero : (b-B)*(g*(p a-p c)*(p f-p d))=0 := by linear_combination minor
  have nz:=mul_ne_zero (mul_ne_zero gain.1.ne' (sub_ne_zero.mpr ne₁)) (sub_ne_zero.mpr ne₂.symm)
  have bb:=sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right nz); subst B
  have prod i t (it : i<t) : g*p i*(1-p t)=G*P i*(1-P t) := by simpa using clear i t it
  have phys i : (0<p i ∧ 0<1-p i) ∧ (0<P i ∧ 0<1-P i) := by
    obtain ⟨u,v,w,x⟩:=physical i; exact ⟨⟨u,by linarith⟩,w,by linarith⟩
  let u:=g*(1-p hi)/(G*(1-P hi)); let v:=g*p lo/(G*P lo)
  have left i (it : i<hi) : P i=u*p i := by
    dsimp [u]; rw [div_mul_eq_mul_div,eq_div_iff (mul_pos gain.2 (phys hi).2.2).ne']
    linear_combination -(prod i hi it)
  have right i (it : lo < i) : 1-P i=v*(1-p i) := by
    dsimp [v]; rw [div_mul_eq_mul_div,eq_div_iff (mul_pos gain.2 (phys lo).2.1).ne']
    linear_combination -(prod lo i it)
  have row i (il : lo < i) (ir : i < hi) : u*p i+v*(1-p i)=1 := by rw [←left i ir,←right i il]; ring
  have both : (u-v)*(p j-p k)=0 := by linear_combination row j lj jh - row k lk kh
  have uv:=sub_eq_zero.mp ((mul_eq_zero.mp both).resolve_right (sub_ne_zero.mpr diff))
  have one : v=1 := by have h:=row j lj jh; rw [uv] at h; linear_combination h
  have eq i : P i=p i := by
    rcases lt_or_eq_of_le (ends i).2 with it|rfl
    · simpa [uv,one] using left i it
    · have h:=right i (lj.trans jh); rw [one] at h; linarith
  have gEq:=prod lo hi (lj.trans jh); rw [eq lo,eq hi] at gEq
  have z : (g-G)*(p lo*(1-p hi))=0 := by linear_combination gEq
  exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
    (mul_pos (phys lo).1.1 (phys hi).1.2).ne'),funext (fun i => (eq i).symm)⟩

/-- **Three distinct interior biases can still leave the order counter uncalibrated.**
A unique middle tag separates two constant groups. The positive gains and all
biases on the two outer groups differ, while every observable pair charge agrees.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random choices. The
two actual panels are local. Proved here. -/
theorem pivot : let p : Fin 5 → ℚ := ![1/4,1/4,1/2,3/4,3/4]
    let P : Fin 5 → ℚ := ![1/3,1/3,1/2,2/3,2/3]
    ∀ i j, i < j → charge p 1 1 i j = charge P (9/8) (15/16) i j := by
  intro p P i j lt; fin_cases i <;> fin_cases j <;> norm_num [p,P,charge] at *

end PileOdds
