/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

namespace MetaMathlibExt
namespace PellTraceSieve
/-- The norm of b+cω, where ω²=ω−6. -/
public def norm (z : ℤ × ℤ) := z.1 ^ 2 + z.1 * z.2 + 6 * z.2 ^ 2
private def candidates (t c : ℤ) : Finset (ℤ×ℤ) :=
  let s := (4*t-23*c^2).sqrt
  {((s-c)/2,c),((-s-c)/2,c)}
/-- The primitive norm fiber in the range used for the census. -/
public def fiber (t : ℤ) := (Finset.Icc (-76:ℤ) 76).biUnion fun c =>
  (candidates t c).filter fun z => norm z=t ∧ z.1.gcd z.2=1
private lemma covered (t : ℤ) (ht : t ≤ 32768) (z : ℤ × ℤ) :
    z∈fiber t ↔ norm z=t ∧ z.1.gcd z.2=1 := by
  simp only [fiber,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_Icc]; constructor
  · rintro ⟨_,_,_,h⟩; exact h
  · intro h; obtain ⟨b,c⟩ := z; have e := h.1
    change b^2+b*c+6*c^2=t at e
    have E : 4*t-23*c^2=(2*b+c)*(2*b+c) := by linarith only [e]
    have cs : c^2≤76^2+152 := by nlinarith [sq_nonneg (2*b+c)]
    have bd : -76≤c ∧ c≤76 := by
      constructor <;> by_contra! hi <;> nlinarith [sq_nonneg (c+77),sq_nonneg (c-77),
        mul_nonneg (show 0≤|c|-77 by rw [sub_nonneg,le_abs]; omega)
          (show 0≤|c|+77 by positivity),sq_abs c]
    refine ⟨c,bd,?_,h⟩
    simp only [candidates,E,Int.sqrt_eq,Int.natCast_natAbs,Finset.mem_insert,Finset.mem_singleton]
    rcases abs_choice (2*b+c) with hh|hh
    · left; rw [hh]; congr 1; omega
    · right; rw [hh]; congr 1; omega
/-- The coefficients of the cube in the quadratic order. -/
public def cube (z : ℤ × ℤ) : ℤ×ℤ :=
  (z.1^3-18*z.1*z.2^2-6*z.2^3,3*z.1^2*z.2+3*z.1*z.2^2-5*z.2^3)
/-- The finite cube image at fixed norm parameter. -/
public def old (a : ℕ) := if a.Coprime 23 then (fiber a).image cube else ∅
/-- The local cube condition on the trace. -/
public def passes (a : ℕ) (z : ℤ × ℤ) := decide (∀ q ∈ a.primeFactors, ∃ j ∈ Finset.range q,
    (2*z.1+z.2)%(q:ℤ)=(j:ℤ)^3%q)
/-- All points with the norm parameter attached. -/
public def surface : Finset (ℕ×(ℤ×ℤ)) := (Finset.Icc (1:ℕ) 32).biUnion fun a =>
  (fiber ((a:ℤ)^3)).image (fun z => (a,z))
private lemma gather (s : Finset ℕ) (t : ℕ → Finset (ℤ × ℤ)) (a : ℕ) (v : ℤ × ℤ) :
    (a,v)∈s.biUnion (fun i => (t i).image (fun u => (i,u))) ↔ a∈s ∧ v∈t a := by
  rw [Finset.mem_biUnion]; constructor
  · rintro ⟨i,hi,h⟩; obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact ⟨hi,hu⟩
  · rintro ⟨ha,hv⟩; exact ⟨a,ha,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
attribute [local irreducible] fiber
private lemma surfaceSpec (a : ℕ) (v : ℤ × ℤ) : (a, v) ∈ surface ↔
    1≤a ∧ a≤32 ∧ norm v=(a:ℤ)^3 ∧ v.1.gcd v.2=1 := by
  have bd (k : ℕ) (hk : k≤32) : (k:ℤ)^3≤32768 := by exact_mod_cast Nat.pow_le_pow_left hk 3
  rw [surface,gather,Finset.mem_Icc]; constructor
  · rintro ⟨⟨h,k⟩,hv⟩; exact ⟨h,k,(covered _ (bd a k) v).mp hv⟩
  · rintro ⟨h,k,hv⟩; exact ⟨⟨h,k⟩,(covered _ (bd a k) v).mpr hv⟩
private lemma oldSpec (a : ℕ) (ha : a ≤ 32) (v : ℤ × ℤ) :
    v∈old a ↔ a.Coprime 23 ∧ ∃ z : ℤ×ℤ,norm z=a ∧ z.1.gcd z.2=1 ∧ cube z=v := by
  have h : (a:ℤ)≤32768 := by omega
  by_cases c : a.Coprime 23
  · rw [old,ite_eq_left c,Finset.mem_image]; simp only [covered _ h,and_assoc]; tauto
  · rw [old,ite_eq_right c]; simp only [Finset.notMem_empty,false_iff,not_and]; intro hc
    contradiction
public def failures := surface.filter fun p => !(passes p.1 p.2)
end PellTraceSieve
open PellTraceSieve

/-- **The cubic trace test on the discriminant minus twenty-three Pell surface.**
For B²+BC+6C²=A³, 1≤A≤32 and gcd(B,C)=1, there are 86 integral points. In the order
ω²=ω−6 the cube of x+yω has coefficients x³−18xy²−6y³ and 3x²y+3xy²−5y³. Exactly 26 points
come from primitive elements of norm x²+xy+6y²=A with A coprime to 23. Every such point passes
the test that 2B+C be a cube modulo every prime dividing A. Another 48 points pass without
being cubes, and 12 fail, four at each of A=13,26,31.

The identity (2B+C)²+23C²=4A³ exhausts each fiber by bounding C and recovering both possible
values of B. At A=6 four of eight points are cubes; (6,−11,5) comes from (x,y)=(1,−1).
At A=13 the four points have (B,C)=(31,12),(−31,−12),(43,−12),(−43,12). In particular
(13,31,12) fails: its trace is 74, which is not a cube modulo 13.

Source: S. Hambleton and F. Lemmermeyer, *Arithmetic of Pell surfaces*,
[§§2,4, pp. 3,7–8](https://arxiv.org/pdf/1108.6305#page=8). The census is restricted to 1≤A≤32. -/
public theorem the_cubic_trace_test_on_the_discriminant_minus_twenty_three_pell_surface :
    (∀ a v,(a,v)∈surface ↔ 1≤a ∧ a≤32 ∧ norm v=(a:ℤ)^3 ∧ v.1.gcd v.2=1) ∧
    (∀ (a : ℕ), a≤32 →∀ v,v∈old a ↔ a.Coprime 23 ∧ ∃ z : ℤ×ℤ,norm z=a ∧ z.1.gcd z.2=1 ∧ cube z=v) ∧
    surface.card=86 ∧ (surface.filter fun p => p.2∈old p.1).card=26 ∧
    (∀ p∈surface,p.2∈old p.1 → passes p.1 p.2=true) ∧
    (surface.filter fun p => p.2∉old p.1 ∧ passes p.1 p.2=true).card=48 ∧
    failures.card=12 ∧ failures.image Prod.fst={13,26,31} ∧
    (∀ a∈({13,26,31}:Finset ℕ),(failures.filter fun p => p.1=a).card=4) ∧
    (fiber (6^3)).card=8 ∧ (old 6).card=4 ∧ cube (1,-1)=(-11,5) ∧
    fiber (13^3)={(31,12),(-31,-12),(43,-12),(-43,12)} := by
  refine ⟨surfaceSpec,oldSpec,?_⟩; decide +kernel
end MetaMathlibExt
