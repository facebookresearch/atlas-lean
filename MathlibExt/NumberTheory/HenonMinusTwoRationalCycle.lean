/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HenonMinusTwo
open Function
/-- The Hénon map at a=1 and b=−2. -/
public def H {R : Type*} [Ring R] (p : R × R) : R×R := (p.2, p.1 + p.2 ^ 2 - 2)
private lemma injective : Injective (H (R:=ℚ)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h; obtain ⟨a,b⟩ := Prod.mk.inj h; dsimp only at a b
  subst v; exact Prod.ext (by linarith) rfl
/-- The four orbit points, with no choice of starting phase. -/
public def cycle : Finset (ℚ×ℚ) := {(0,0),(0,-2),(-2,2),(2,0)}
private def coord (p : ℚ × ℚ) (k : ℕ) := (H^[k] p).1
private lemma rec (p : ℚ × ℚ)
    (k : ℕ) : (coord p (k + 1)) ^ 2 = coord p (k + 2) - coord p k + 2 := by
  simp only [coord,iterate_succ_apply',H]; ring
private lemma replicate {p : ℚ × ℚ} {n : ℕ} (h : IsPeriodicPt H n p) (k : ℕ) : coord p
    (k+n)=coord p k := by
  unfold coord; rw [iterate_add_apply,h.eq]
private lemma maximum {p : ℚ × ℚ} {n : ℕ} (hn : 0 < n) (h : IsPeriodicPt H n p) (w : ℚ → ℚ) :
    ∃ k : ℕ,∀ j,w (coord p j)≤w (coord p (k+1)) := by
  obtain ⟨z,_,hz⟩ := (Finset.range n).exists_max_image (fun i => w (coord p i))
    (Finset.nonempty_range_iff.mpr hn.ne')
  refine ⟨z+n-1,fun j => ?_⟩; rw [show z+n-1+1=z+n by omega,replicate h]
  have e : coord p (j%n)=coord p j := congrArg Prod.fst (h.iterate_mod_apply j)
  rw [←e]; exact hz _ (Finset.mem_range.mpr (Nat.mod_lt _ hn))
private lemma padicBound {p : ℚ × ℚ} {n : ℕ} (hn : 0 < n) (h : IsPeriodicPt H n p)
    (l : ℕ) [Fact l.Prime] (j : ℕ) : padicNorm l (coord p j)≤1 := by
  obtain ⟨k,b⟩ := maximum hn h (padicNorm l); apply (b j).trans; by_contra! big
  let M := padicNorm l (coord p (k+1)); have m : 1<M := big
  have t : padicNorm l (2:ℚ)≤1 := padicNorm.of_nat 2
  have ne : padicNorm l (coord p (k+2)-coord p k)≤M := padicNorm.sub.trans (max_le (b _) (b _))
  have z : M*M≤M := by
    change padicNorm l (coord p (k+1))*_≤_; rw [←padicNorm.mul,←sq,rec]
    exact padicNorm.nonarchimedean.trans (max_le ne (t.trans m.le))
  nlinarith [mul_pos (sub_pos.mpr m) (lt_trans zero_lt_one m)]
private lemma denominator {p : ℚ × ℚ} {n : ℕ} (hn : 0 < n) (h : IsPeriodicPt H n p) (j : ℕ) :
    (coord p j).den=1 := by
  let q := coord p j; change q.den=1; by_contra neq
  obtain ⟨l,hl,d⟩ := Nat.exists_prime_and_dvd neq; let : Fact l.Prime := ⟨hl⟩
  have t := padicBound hn h l j; change padicNorm l q≤1 at t
  have nd : ¬(l:ℤ) ∣ q.num := by
    intro k; have a : l ∣ q.num.natAbs := by exact_mod_cast (Int.natAbs_dvd_natAbs.mpr k)
    exact hl.not_dvd_one (q.reduced ▸ Nat.dvd_gcd a d)
  have a := (padicNorm.int_eq_one_iff q.num).mpr nd
  have b := (padicNorm.nat_lt_one_iff q.den).mpr d
  have z : padicNorm l (q.den:ℚ)≠0 := padicNorm.ne_zero (by exact_mod_cast q.den_nz)
  nth_rw 1 [←Rat.num_div_den q,padicNorm.div,a] at t
  have u := (div_le_iff₀ (lt_of_le_of_ne (padicNorm.nonneg _) z.symm)).mp t; linarith
private lemma small {p : ℚ × ℚ} {n : ℕ} (hn : 0 < n) (h : IsPeriodicPt H n p) (j : ℕ) : |coord p
    j|≤2 := by
  obtain ⟨k,b⟩ := maximum hn h abs; apply (b j).trans
  have z := rec p k; have h1 := le_abs_self (coord p (k+2)); have h2 := neg_le_abs (coord p k)
  have sqb : |coord p (k+1)|^2≤2*|coord p (k+1)|+2 := by rw [sq_abs]; linarith [b (k+2),b k]
  have e := Rat.intCast_num_of_den_eq_one (denominator hn h (k+1)); rw [←e] at sqb ⊢
  have bnd : |(coord p (k+1)).num|^2≤2*|(coord p (k+1)).num|+2 := by exact_mod_cast sqb
  have z : |(coord p (k+1)).num|≤2 := by
    by_contra! big; have n0 : 0≤|(coord p (k+1)).num|-3 := by omega
    nlinarith [mul_nonneg n0 (show 0≤|(coord p (k+1)).num|+1 by positivity)]
  exact_mod_cast z
/-- The integer square used after proving the rational bounds. -/
public def box := (Finset.Icc (-2:ℤ) 2).product (Finset.Icc (-2:ℤ) 2)
/-- Casting both coordinates of an integral state. -/
public def cast (z : ℤ × ℤ) : ℚ×ℚ := (z.1, z.2)
private lemma boxed {p : ℚ × ℚ} {n : ℕ} (hn : 0 < n)
    (h : IsPeriodicPt H n p) : ∃ z ∈ box, cast z = p := by
  have e i := Rat.intCast_num_of_den_eq_one (denominator hn h i)
  have b (i : ℕ) : (-2:ℤ)≤(coord p i).num ∧ (coord p i).num≤2 := by
    have v := small hn h i; rw [←e] at v; exact_mod_cast abs_le.mp v
  exact ⟨((coord p 0).num,(coord p 1).num),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (b 0),
    Finset.mem_Icc.mpr (b 1)⟩,Prod.ext (e 0) (e 1)⟩
/-- First exit from the proven trapping bound, through eight steps. -/
public def exit (z : ℤ × ℤ) := (List.range 9).find? (fun i => decide (H^[i] z∉box))
private lemma comm : Semiconj cast (H (R:=ℤ)) H := by rintro ⟨x,y⟩; simp [cast,H]
private lemma only {p : ℚ × ℚ} {n : ℕ} (hn : 0 < n) (h : IsPeriodicPt H n p) : p ∈ cycle := by
  obtain ⟨z,hz,rfl⟩ := boxed hn h
  have confined (i : ℕ) : H^[i] z∈box := by
    have hp : IsPeriodicPt H n (H^[i] (cast z)) := h.map ((Function.Commute.refl H).iterate_left i)
    obtain ⟨v,hv,ev⟩ := boxed hn hp
    have einj : Injective cast := by
      rintro ⟨a,b⟩ ⟨c,d⟩ e; obtain ⟨l,r⟩ := Prod.mk.inj e
      exact Prod.ext (by exact_mod_cast l) (by exact_mod_cast r)
    rw [←comm.iterate_right i z] at ev; exact (einj ev) ▸ hv
  have e : exit z=none := List.find?_eq_none.mpr (fun i _ => by simp [confined i])
  exact (by decide +kernel : ∀ v∈box,exit v=none → cast v∈cycle) z hz e
end HenonMinusTwo
open HenonMinusTwo Function

/-- **The only rational cycle of the Hénon map with parameters one and minus two.**
For H(x,y)=(y,x+y²−2), the only rational periodic points form the cycle
(0,0) → (0,−2) → (−2,2) → (2,0) → (0,0). There are no rational tails into the cycle:
H is invertible with inverse (x,y)↦(y−x²+2,x).

Indeed the first coordinates of any rational cycle satisfy aⱼ₊₂=aⱼ+aⱼ₊₁²−2. At each prime,
if the greatest local absolute value M in the period exceeded one, the recurrence and the
ultrametric inequality would give M²≤M. Hence every denominator is one. At the real place
the triangle inequality gives M²≤2M+2; integrality now forces M≤2. Of the 25 integral pairs
in this square, the 21 outside the cycle leave it in 1 through 8 steps with respective counts
8,5,3,1,1,1,1,1; (−1,2) is the unique pair requiring eight steps. The bound applies to every
rational period, not just periods up to eight.

Source: J. H. Silverman, *Number Theoretic Properties of Difference Equations Associated to
Hénon Maps*, [slides 3 and 9](https://www.math.brown.edu/johsilve/Presentations/JMM2012_Henon.pdf#page=10),
gives the map and the four-cycle. Exhaustivity for these parameters follows from the bounds. -/
public theorem the_only_rational_cycle_of_the_henon_map_with_parameters_one_and_minus_two :
    (∀ p : ℚ×ℚ,p∈periodicPts H ↔ p∈cycle) ∧ (∀ p∈cycle,minimalPeriod H p=4) ∧
    (∀ p : ℚ×ℚ,∀ n : ℕ,H^[n] p∈cycle → p∈cycle) ∧
    ((List.range 8).map fun i => (box.filter fun z => exit z=some (i+1)).card)=[8,5,3,1,1,1,1,1] ∧
    box.filter (fun z => exit z=some 8)={(-1,2)} := by
  have ret : ∀ p∈cycle,IsPeriodicPt H 4 p := by decide +kernel
  have iff (p : ℚ×ℚ) : p∈periodicPts H ↔ p∈cycle := by
    constructor
    · rintro ⟨n,hn,h⟩; exact only hn h
    · intro h; exact ⟨4,by decide,ret p h⟩
  refine ⟨iff,?_,?_,by decide +kernel,by decide +kernel⟩
  · intro p h; have div := (ret p h).minimalPeriod_dvd
    have pos := (ret p h).minimalPeriod_pos (by decide)
    have avoid : ∀ p∈cycle,∀ j∈Finset.Icc 1 3,¬IsPeriodicPt H j p := by decide +kernel
    have bd := Nat.le_of_dvd (by decide : 0<4) div
    by_contra ne
    exact avoid p h _ (Finset.mem_Icc.mpr ⟨pos,by omega⟩) (isPeriodicPt_minimalPeriod H p)
  · intro p n h; apply (iff p).mp; refine ⟨4,by decide,?_⟩; apply injective.iterate n
    rw [((Function.Commute.refl H).iterate_iterate n 4) p]; exact ret _ h
end MetaMathlibExt
