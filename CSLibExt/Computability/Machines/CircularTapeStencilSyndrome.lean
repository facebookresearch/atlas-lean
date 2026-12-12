/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-! # Inverting cyclic additive write stencils -/

@[expose] public section
namespace RingStencil
open Polynomial

/-- **A write mask scales and cyclically shifts one fixed stencil on an $n$-cell tape.**
The coefficient at each offset is its write amplitude. Polynomial multiplication adds
the shifted contributions; reducing modulo $X^n-1$ wraps positions around the tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and symbols, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed cells. Defined here. -/
noncomputable def written {K : Type*} [Field K] (n : Nat) (p s : K[X]) := (p*s)%(X^n-1)

/-- **A cyclic tape target is reachable exactly when the stencil gcd divides it.**
For $n>0$ cells over a field, take the gcd of the write polynomial and $X^n-1$.
For a reachable target there is exactly one mask of degree less than that of the
quotient of $X^n-1$ by the gcd. Every other successful mask has the same remainder
modulo this quotient. A target polynomial denotes its reduced tape; the zero stencil
can only produce the zero tape, and a nonzero constant quotient admits only the zero
reduced mask.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and symbols, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape positions. The additive cyclic write model is defined here. Proved here. -/
theorem masks {K : Type*} [Field K] [DecidableEq K] (n : Nat) (pos : 0 < n) (p y : K[X]) :
    let F : K[X] := X^n-1; let g := EuclideanDomain.gcd p F; let m := F/g
    let hit := fun s => written n p s=y%F
    ((∃ s,hit s) ↔ g ∣ y) ∧ (∀ s t,written n p s=written n p t ↔ m ∣ s-t) ∧
    (g ∣ y → ∃! r,hit r ∧ r.degree<m.degree ∧ ∀ s,hit s ↔ s%m=r) := by
  classical
  intro F g m hit
  have fnz : F≠0 := (Polynomial.monic_X_pow_sub_C (1:K) (Nat.ne_of_gt pos)).ne_zero
  have gp : g ∣ p := EuclideanDomain.gcd_dvd_left ..
  have gf : g ∣ F := EuclideanDomain.gcd_dvd_right ..
  have gnz : g≠0 := fun e => fnz (by simpa [e] using gf)
  obtain ⟨a,pa⟩ := gp; obtain ⟨b,fb⟩ := gf
  have bm : m=b := by dsimp [m]; rw [fb,mul_div_cancel_left₀ _ gnz]
  have nz : m≠0 := by rw [bm]; intro e; apply fnz; rw [fb,e,mul_zero]
  let u := EuclideanDomain.gcdA p F; let v := EuclideanDomain.gcdB p F
  have bez : g=p*u+F*v := EuclideanDomain.gcd_eq_gcd_ab ..
  have cop : IsCoprime m a := by
    refine ⟨v,u,?_⟩; apply mul_left_cancel₀ gnz
    calc g*(v*m+u*a)=F*v+p*u := by rw [bm,fb,pa]; ring
         _ = g*1 := by rw [add_comm,←bez,mul_one]
  have modiff (s t z : K[X]) : s%z=t%z ↔ z ∣ s-t := by
    constructor
    · intro e; refine ⟨s/z-t/z,?_⟩; have l := EuclideanDomain.mod_add_div s z
      have r := EuclideanDomain.mod_add_div t z; rw [e] at l; linear_combination r-l
    · exact Polynomial.mod_eq_of_dvd_sub
  have same (s t : K[X]) : written n p s=written n p t ↔ m ∣ s-t := by
    change (p*s)%F=(p*t)%F ↔ _; rw [modiff,←mul_sub]; constructor
    · rintro ⟨h,e⟩; apply cop.dvd_of_dvd_mul_left; refine ⟨h,?_⟩; apply mul_left_cancel₀ gnz
      simpa only [bm,fb,pa,mul_assoc] using e
    · rintro ⟨h,e⟩; refine ⟨a*h,?_⟩; rw [e,bm,pa,fb]; ring
  have reach : (∃ s,hit s) ↔ g ∣ y := by
    constructor
    · rintro ⟨s,ok⟩; have h := (modiff (p*s) y F).1 ok; obtain ⟨t,eq⟩ := h
      refine ⟨a*s-b*t,?_⟩; rw [pa,fb] at eq; linear_combination -eq
    · rintro ⟨k,rfl⟩; refine ⟨u*k,(modiff ..).2 ⟨-(v*k),?_⟩⟩; linear_combination -k*bez
  refine ⟨reach,same,?_⟩; intro ok; obtain ⟨s,hs⟩ := reach.2 ok; let r := s%m
  have deg : r.degree<m.degree := Polynomial.degree_mod_lt _ nz
  have reduced : r%m=r := (Polynomial.mod_eq_self_iff nz).2 deg
  have rep (t) : hit t ↔ t%m=r := by
    change written n p t=y%F ↔ _; rw [←hs,same,←modiff]
  refine ⟨r,⟨(rep r).2 reduced,deg,rep⟩,?_⟩; rintro t ⟨ht,dt,_⟩
  exact ((Polynomial.mod_eq_self_iff nz).2 dt).symm.trans ((rep t).1 ht)

end RingStencil
