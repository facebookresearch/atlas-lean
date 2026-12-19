/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

namespace MetaMathlibExt
namespace PellNorm229
public abbrev Pair := ℤ × ℤ
/-- The quadratic norm at discriminant 229. -/
public def N (v : Pair) := v.1^2 + v.1*v.2 - 57*v.2^2
/-- Product of two elements in the basis 1,ω with ω²=ω+57. -/
public def mul (u v : Pair) : Pair :=
  (u.1*v.1+57*u.2*v.2, u.1*v.2+u.2*v.1+u.2*v.2)
/-- Multiplication by the norm-one unit 106+15ω and its inverse. -/
public def up (z : Pair) : Pair := mul (106,15) z
public def down (z : Pair) : Pair := mul (121,-15) z
public def positive : Finset Pair :=
  {(15,2),(17,-2),(92,13),(105,-13),(3300,467),(3767,-467),(20867,2953),(23820,-2953)}
public def both := positive ∪ positive.image (fun v => -v)
private abbrev check (c : ℤ) (v : Pair) := N v=27 ∧ v.1.gcd c=1
private lemma enum : ∀ c ∈ Finset.Icc (-5000:ℤ) 5000,
    let s := (229*c^2+108).sqrt
    ∀ t ∈ ({s,-s}:Finset ℤ), let v := ((t-c)/2,c); check c v → v∈both := by
  have tab : ∀ i : Fin 101,∀ j : Fin 100,
      let c : ℤ := 100*i.val+j.val-5000
      let s := (229*c^2+108).sqrt
      ∀ t ∈ ({s,-s}:Finset ℤ),let v := ((t-c)/2,c); check c v → v∈both := by decide +kernel
  intro c hc; rw [Finset.mem_Icc] at hc
  let i : Fin 101 := ⟨(c+5000).toNat/100,by omega⟩
  let j : Fin 100 := ⟨(c+5000).toNat%100,Nat.mod_lt _ (by decide)⟩
  have e : 100*(i.val:ℤ)+j.val-5000=c := by dsimp [i,j]; omega
  have h := tab i j; dsimp only at h; rw [e] at h; exact h
private lemma classified (v : Pair) : v∈both ↔ N v=27 ∧ v.1.gcd v.2=1 ∧ |v.2|≤5000 := by
  constructor
  · exact (by decide +kernel : ∀ w∈both,N w=27 ∧ w.1.gcd w.2=1 ∧ |w.2|≤5000) v
  · obtain ⟨b,c⟩ := v; rintro ⟨h,g,hc⟩; change b^2+b*c-57*c^2=27 at h
    have e : 229*c^2+108=(2*b+c)*(2*b+c) := by linarith only [h]
    have t : 2*b+c∈({(229*c^2+108).sqrt,-(229*c^2+108).sqrt}:Finset ℤ) := by
      rw [e,Int.sqrt_eq,Int.natCast_natAbs]; simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases abs_choice (2*b+c) with h|h <;> omega
    have l := enum c (Finset.mem_Icc.mpr (abs_le.mp hc)) (2*b+c) t
    rw [show (2*b+c-c)/2=b by omega] at l; exact l ⟨h,g⟩
/-- The primitive cubic-surface composition after removing content e³ from the product. -/
public def compose (e : ℤ) (p q : ℤ × Pair) : ℤ × Pair :=
  let z := mul p.2 q.2; (p.1*q.1/e^2,z.1/e^3,z.2/e^3)
end PellNorm229
open PellNorm229

/-- **A bounded norm fiber and a cancellation on the Pell surface of discriminant 229.**
On B²+BC−57C²=A³, the fiber A=3 with |C|≤5000 has exactly sixteen primitive points. Its pairs
with positive trace 2B+C are (15,2),(17,−2),(92,13),(105,−13),(3300,467),(3767,−467),
(20867,2953),(23820,−2953); the others are their negatives. The equality (2B+C)²=229C²+108
checks both possibilities for the trace, so there is no assumed bound on B.

Put ω²=ω+57. Multiplication by 106+15ω gives U(B,C)=(106B+855C,15B+121C). The eight positive
pairs are Uʲ(17,−2) for j=−1,0,1,2 and Uʲ(15,2) for j=−2,−1,0,1. In the surface law the
product of 92+13ω and 17−2ω is 82+11ω, corresponding to (9,82,11). Multiplying by 93−11ω
gives 729=9³. Removing this content and dividing the first coordinate by 9² yields (1,1,0).

Source: S. Hambleton and F. Lemmermeyer, *Arithmetic of Pell surfaces*,
[Figure 3 and Proposition 5.2, pp. 8–9](https://arxiv.org/pdf/1108.6305#page=9).
The bounded enumeration and the unit orbits use the explicit norm and product. -/
public theorem a_bounded_norm_fiber_and_a_cancellation_on_the_pell_surface_of_discriminant_229 :
    (∀ v : Pair,v∈both ↔ N v=27 ∧ v.1.gcd v.2=1 ∧ |v.2|≤5000) ∧ both.card=16 ∧
    positive=both.filter (fun v => 0<2*v.1+v.2) ∧
    positive={down (17,-2),(17,-2),up (17,-2),up (up (17,-2)),
      down (down (15,2)),down (15,2),(15,2),up (15,2)} ∧
    (∀ v,up (down v)=v ∧ down (up v)=v ∧ N (up v)=N v) ∧
    mul (92,13) (17,-2)=(82,11) ∧ mul (82,11) (93,-11)=(729,0) ∧
    compose 1 (3,92,13) (3,17,-2)=(9,82,11) ∧ compose 9 (9,82,11) (9,93,-11)=(1,1,0) := by
  refine ⟨classified,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  rintro ⟨b,c⟩; simp only [up,down,mul,N,Prod.mk.injEq]; constructor
  · constructor <;> ring
  · constructor
    · constructor <;> ring
    · ring
end MetaMathlibExt
