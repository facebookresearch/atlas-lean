/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace PersiflageEta
open PowerSeries
noncomputable section
/-- **The level-23 eta product.** `eta` is $q\cdot P(q)\cdot P(q^{23})$, where $P$ is Mathlib's
`pentagonalSeries`, $\sum_k(-1)^kq^{k(3k-1)/2}$. By Euler's pentagonal number theorem
$P(q)=\prod_{j\ge1}(1-q^j)$, so `eta` is $q\prod_{j\ge1}(1-q^j)(1-q^{23j})$. -/
public def eta : PowerSeries ℤ := ((pentagonalSeries ℤ)*(expand 23 (by decide)
    (pentagonalSeries ℤ)))*X
private def eTabPart0 : Array ℤ := #[1,-1,-1,0,0,1,0,1,0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,1,0,0,0,
    1,0,0,0,0,0]
private def eTabPart1 : Array ℤ := #[0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,
    0,0,0,0,0]
private def eTabPart2 : Array ℤ := #[0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0,0]
private def eTabPart3 : Array ℤ := #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,
    0,0,-1,0]
private def eTabPart4 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,
    0,0,0,0]
private def eTabPart5 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,
    -1,0,0,0,0]
private def eTabPart6 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
    0,0,1,0]
private def eTabPart7 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,
    0,0,0,0]
private def eTabPart8 : Array ℤ := #[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,1]
private def eTabPart9 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart10 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,
    0,0,0,0,0]
private def eTabPart11 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
    0,0,0,0]
private def eTabPart12 : Array ℤ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart13 : Array ℤ := #[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,
    0,0,0,0,0]
private def eTabPart14 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0]
private def eTabPart15 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart16 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart17 : Array ℤ := #[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart18 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
private def eTab (n : ℕ) : ℤ := ((#[eTabPart0,eTabPart1,eTabPart2,eTabPart3,eTabPart4,
    eTabPart5,eTabPart6,eTabPart7,
    eTabPart8,eTabPart9,eTabPart10,eTabPart11,eTabPart12,eTabPart13,eTabPart14,eTabPart15,
    eTabPart16,eTabPart17,eTabPart18] : Array (Array ℤ))[n/32]!).getD (n%32) 0
private def idxPart0 : Array ℤ := #[0,1,-1,0,0,2,0,-2,0,0,0,0,3,0,0,-3,0,0,0,0,0,0,4,0,0,0,-4,
    0,0,0,0,0]
private def idxPart1 : Array ℤ := #[0,0,0,5,0,0,0,0,-5,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,-6,0,0,
    0,0,0,0]
private def idxPart2 : Array ℤ := #[0,0,0,0,0,0,7,0,0,0,0,0,0,-7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    8,0,0,0]
private def idxPart3 : Array ℤ := #[0,0,0,0,-8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,
    0,0,-9,0]
private def idxPart4 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,
    -10,0,0,0,0]
private def idxPart5 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,
    -11,0,0,0,0]
private def idxPart6 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,
    0,0,-12,0]
private def idxPart7 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,
    0,0,0,0]
private def idxPart8 : Array ℤ := #[0,0,0,0,-13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,14]
private def idxPart9 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,-14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart10 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-15,0,
    0,0,0,0,0]
private def idxPart11 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,
    0,0,0,0]
private def idxPart12 : Array ℤ := #[0,0,0,0,0,0,0,0,-16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart13 : Array ℤ := #[0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-17,
    0,0,0,0,0]
private def idxPart14 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,18,0,0]
private def idxPart15 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-18,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart16 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart17 : Array ℤ := #[0,0,0,0,0,0,0,-19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart18 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,0,0,0]
private def idx (n : ℕ) : ℤ := ((#[idxPart0,idxPart1,idxPart2,idxPart3,idxPart4,idxPart5,
    idxPart6,idxPart7,idxPart8,
    idxPart9,idxPart10,idxPart11,idxPart12,idxPart13,idxPart14,idxPart15,idxPart16,
    idxPart17,idxPart18] : Array (Array ℤ))[n/32]!).getD (n%32) 0
private lemma ec (n : ℕ) (hn : n ≤ 600) : PowerSeries.coeff n (PowerSeries.pentagonalSeries
    ℤ)=eTab n := by
  by_cases h:n∈Set.range pentagonal
  · obtain ⟨k,rfl⟩:=h
    have g:=two_mul_natCast_pentagonal k; have le : (pentagonal k:ℤ)≤600 := by exact_mod_cast hn
    have bd : -25≤k ∧ k≤25 := by constructor <;> by_contra! h <;> nlinarith
    let i : Fin 51 := ⟨(k+25).toNat,by omega⟩
    have e : k=(i.val:ℤ)-25 := by dsimp [i]; omega
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,Int.coe_negOnePow,e,pentagonal_def]
    rw [e,pentagonal_def] at hn
    exact (by decide +kernel : ∀ i:Fin 51,let k:ℤ:=i.val-25; let j:=(k*(3*k-1)/2).toNat
      j≤600 → (-1:ℤ)^k.natAbs=eTab j) i hn
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]; symm; by_contra ne
    apply h; refine ⟨idx n,?_⟩; rw [pentagonal_def]
    have e : ∀ i j:Fin 25,let n:=25*i.val+j.val
    n≤600 → eTab n≠0 → ((idx n*(3*idx n-1)/2).toNat)=n := by decide +kernel
    let i : Fin 25 := ⟨n/25,by omega⟩; let j : Fin 25 := ⟨n%25,Nat.mod_lt _ (by decide)⟩
    have eq:n=25*i.val+j.val := by dsimp [i,j]; omega
    exact Eq.mpr (congrArg (fun t => (idx t*(3*idx t-1)/2).toNat=t) eq) (e i j (eq ▸ hn) (eq ▸ ne))
private def valsPart0 : Array ℤ := #[0,1,-1,-1,0,0,1,0,1,0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,1,-1,1,
    1,1,0,-1,0,-1]
private def valsPart1 : Array ℤ := #[0,0,0,0,0,0,0,1,0,-1,0,0,0,0,-1,-1,1,1,-1,0,0,0,-1,0,0,0,
    1,2,0,0,1,0]
private def valsPart2 : Array ℤ := #[1,0,0,0,0,-1,0,-1,0,-1,0,-1,0,0,-1,0,0,-1,1,0,0,0,0,1,0,
    0,0,0,0,1,1,0]
private def valsPart3 : Array ℤ := #[0,0,-1,0,0,2,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,1,0,
    1,0,0,0,-1]
private def valsPart4 : Array ℤ := #[-1,0,0,-1,0,0,0,0,0,0,1,-1,0,1,1,0,0,0,1,-1,0,0,1,-1,0,0,
    0,0,0,0,0,0]
private def valsPart5 : Array ℤ := #[0,0,1,-1,0,0,0,2,0,0,0,0,0,2,-1,0,0,-2,0,-1,0,0,0,0,1,0,
    -1,0,0,0,0,0]
private def valsPart6 : Array ℤ := #[-1,-1,0,0,0,-1,0,0,1,0,-2,0,0,0,0,0,1,0,0,2,0,1,0,0,1,0,
    0,1,0,0,0,2]
private def valsPart7 : Array ℤ := #[0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,-1,0,0,-1,0,0,0,-1,0,-1,
    0,0,0,0,0,1,0]
private def valsPart8 : Array ℤ := #[0,-1,0,0,0,0,1,0,0,0,0,0,0,-1,0,2,0,0,0,0,0,-1,1,0,0,0,
    -1,0,0,0,0,0]
private def valsPart9 : Array ℤ := #[0,1,0,0,0,0,1,0,0,0,0,-1,0,0,1,-2,0,0,0,2,0,0,0,-1,1,0,0,
    0,0,2,0,0]
private def valsPart10 : Array ℤ := #[0,0,0,0,0,-1,1,0,-1,0,0,-1,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,
    -2,2,0,-1,0,-1]
private def valsPart11 : Array ℤ := #[0,-1,2,0,0,0,1,0,0,1,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,-1,1,
    0,0,0,1,0,0]
private def valsPart12 : Array ℤ := #[1,0,1,0,0,0,0,0,1,1,1,0,0,-1,0,0,-1,0,0,1,0,0,0,0,0,-1,
    0,0,0,0,0,0]
private def valsPart13 : Array ℤ := #[0,1,0,0,0,0,-2,0,0,0,-1,0,0,0,0,0,-1,0,0,0,0,0,-1,-1,0,
    0,0,-1,0,0,-2,0]
private def valsPart14 : Array ℤ := #[0,2,0,0,0,1,0,0,0,0,0,0,0,-1,0,2,1,0,1,0,0,0,0,0,2,0,0,
    0,0,0,1,0]
private def valsPart15 : Array ℤ := #[0,0,0,0,0,0,0,-1,0,1,0,-1,0,0,0,0,1,0,0,-1,0,-2,0,0,0,0,
    0,0,0,-1,0,0]
private def valsPart16 : Array ℤ := #[1,0,1,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,1,
    0,0,-1,-2,0]
private def valsPart17 : Array ℤ := #[0,0,0,-1,0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,
    0,0,0,0,0,1]
private def valsPart18 : Array ℤ := #[0,-1,-1,1,0,0,0,0,-1,0,0,-1,0,0,0,1,0,2,0,0,0,0,1,2,-1]
private def vals (n : ℕ) : ℤ := ((#[valsPart0,valsPart1,valsPart2,valsPart3,valsPart4,
    valsPart5,valsPart6,valsPart7,
    valsPart8,valsPart9,valsPart10,valsPart11,valsPart12,valsPart13,valsPart14,valsPart15,
    valsPart16,valsPart17,valsPart18] : Array (Array ℤ))[n/32]!).getD (n%32) 0
set_option maxHeartbeats 1900000 in
-- The product convolution is tested at every degree through 600.
private lemma coeffEta (n : ℕ) (hn : n ≤ 600) : coeff n eta = vals n := by
  cases n with
  | zero =>
    rw [eta,coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,mul_zero]
    decide +kernel
  | succ n =>
    rw [eta,coeff_succ_mul_X,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc _ = ∑ j ∈ Finset.range (n+1), eTab j*(if 23∣n-j then eTab ((n-j)/23) else 0) := by
           apply Finset.sum_congr rfl; intro j hj; have h:=Finset.mem_range.mp hj
           rw [ec _ (by omega),coeff_expand]; split
           · rw [ec _ (by omega)]
           · rfl
         _ = vals (n+1) := by
           let i:Fin 25:=⟨n/25,by omega⟩; let j:Fin 25:=⟨n%25,Nat.mod_lt _ (by decide)⟩
           have e : n=25*i.val+j.val := by dsimp [i,j]; omega
           rw [e] at hn ⊢; exact (by decide +kernel : ∀ i j:Fin 25,let n:=25*i.val+j.val
             n<600 → (∑ t ∈ Finset.range (n+1),eTab t*(if 23∣n-t then eTab ((n-t)/23) else
               0))=vals (n+1)) i j (by omega)
/-- The two reduced binary quadratic forms of discriminant $-23$: $x^2+xy+6y^2$ for `false` and
$2x^2+xy+3y^2$ for `true`. -/
public def form (b : Bool) (x y : ℤ) : ℤ := if b then 2*x^2+x*y+3*y^2 else x^2+x*y+6*y^2
/-- The number of integer pairs $(x,y)$ with `form b x y = n`. -/
public def reps (b : Bool) (n : ℕ) := Nat.card {v:ℤ×ℤ // form b v.1 v.2=n}
private def d (b : Bool) : ℤ := if b then 6 else 12
private def rad (b : Bool) (n : ℕ) (x : ℤ) := 2*d b*n-23*x^2
private def ys (b : Bool) (n : ℕ) (x : ℤ) := let t:=(rad b n x).sqrt
  ({(t-x)/(d b),(-t-x)/(d b)}:Finset ℤ).filter fun y => form b x y=n
private lemma roots (b : Bool) (n : ℕ) (x y : ℤ) : y∈ys b n x ↔ form b x y=n := by
  simp only [ys,Finset.mem_filter]; constructor
  · exact And.right
  · intro h; refine ⟨?_,h⟩
    have q : rad b n x=(d b*y+x)^2 := by cases b <;> simp [d,rad,form] at h ⊢ <;> linarith
    rw [q,pow_two,Int.sqrt_eq]; simp only [Finset.mem_insert,Finset.mem_singleton]
    have dd : d b≠0 := by cases b <;> decide
    rcases le_total 0 (d b*y+x) with le|le
    · left; rw [Int.natCast_natAbs,abs_of_nonneg le,add_sub_cancel_right,
      Int.mul_ediv_cancel_left _ dd]
    · right; rw [Int.natCast_natAbs,abs_of_nonpos le,neg_neg,add_sub_cancel_right,
      Int.mul_ediv_cancel_left _ dd]
private def total (b : Bool) (n : ℕ) := ∑ i:Fin 81,(ys b n ((i.val:ℤ)-40)).card
private lemma rc (b : Bool) (n : ℕ) (hn : n ≤ 600) : reps b n=total b n := by
  classical
  have bound {x y:ℤ} (h : form b x y=n) : -40≤x ∧ x≤40 := by
    have h' : (n:ℤ)≤600 := by exact_mod_cast hn
    have e : 23*x^2≤24*n := by
      cases b <;> simp [form] at h <;> nlinarith [sq_nonneg (x+12*y),sq_nonneg (x+6*y)]
    constructor <;> by_contra! lo <;> nlinarith
  have pairEq {i j:Fin 81} {u:↥(ys b n ((i.val:ℤ)-40))} {v:↥(ys b n ((j.val:ℤ)-40))}
      (h:i=j) (e:u.val=v.val) : (⟨i,u⟩ : (i:Fin 81) × ↥(ys b n ((i.val:ℤ)-40)))=⟨j,v⟩ := by
    subst j; rw [Subtype.ext e]
  let eqv : {v:ℤ×ℤ // form b v.1 v.2=n} ≃ (i:Fin 81) × ↥(ys b n ((i.val:ℤ)-40)) := {
    toFun:=fun ⟨⟨x,y⟩,h⟩ =>
      ⟨⟨(x+40).toNat,by have := bound h; omega⟩,y,(roots ..).mpr (by
        have := bound h; simpa only [show ((x+40).toNat:ℤ)-40=x by omega] using h)⟩
    invFun:=fun ⟨i,y⟩ => ⟨((i.val:ℤ)-40,y.1),(roots ..).mp y.2⟩
    left_inv:=by rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; ext <;> dsimp; have := bound h; omega
    right_inv:=by rintro ⟨i,y⟩; apply pairEq (by apply Fin.ext; dsimp; omega); rfl }
  rw [reps,Nat.card_congr eqv,Nat.card_sigma]; simp [total,Nat.card_eq_fintype_card]
/-- The residues $x\in\{0,\dots,p-1\}$ with $x^3+1\equiv x\pmod p$, that is, the roots of
$X^3-X+1$ modulo $p$. -/
public def cubic (p : ℕ) := (Finset.range p).filter fun x => (x^3+1)%p=x%p
/-- The indices $0,\dots,600$. -/
public abbrev I := Fin 601
/-- The triple $(a_p,r_0(p),r_1(p))$: the coefficient of $q^p$ in `eta`, and the numbers of
representations of $p$ by `form false` and by `form true`. -/
public def kind (p : I) := (coeff p.val eta,reps false p.val,reps true p.val)
/-- The four triples of the main theorem: $(0,0,0)$, $(-1,0,2)$, $(2,4,0)$ and $(1,2,0)$. -/
public def types : Fin 4 → ℤ×ℕ×ℕ := ![(0,0,0),(-1,0,2),(2,4,0),(1,2,0)]
/-- The counts $55,39,14,1$ that the main theorem attaches to the four entries of `types`. -/
public def counts : Fin 4 → ℕ := ![55,39,14,1]
/-- The primes $5,2,59,23$ that the main theorem gives as the least prime of each entry of
`types`. -/
public def first : Fin 4 → ℕ := ![5,2,59,23]
private def t0Part0 : Array ℕ := #[1,2,0,0,2,0,4,0,4,2,0,0,4,0,0,0,2,0,4,0,0,0,0,2,4,2,4,4,0,0,0,0]
private def t0Part1 : Array ℕ := #[4,0,0,0,6,0,0,4,0,0,0,0,0,0,0,0,8,2,0,0,4,0,4,0,0,0,4,4,0,0,4,0]
private def t0Part2 : Array ℕ := #[6,0,0,0,0,0,0,0,8,0,0,0,0,0,4,0,0,2,4,0,0,0,0,4,0,0,0,0,2,4,4,0]
private def t0Part3 : Array ℕ := #[8,0,0,0,2,4,0,0,4,0,0,0,8,0,0,0,0,0,0,0,4,4,0,0,0,2,0,4,4,0,0,0]
private def t0Part4 : Array ℕ := #[4,0,0,0,0,0,0,0,0,0,4,0,0,4,4,0,10,0,4,0,0,0,4,0,0,0,0,0,8,0,0,0]
private def t0Part5 : Array ℕ := #[0,0,8,0,4,0,0,4,0,2,0,0,0,4,4,0,0,0,0,0,0,0,0,0,4,0,4,0,4,0,0,0]
private def t0Part6 : Array ℕ := #[8,0,0,0,2,0,0,0,4,0,0,0,0,0,0,2,8,0,0,4,0,4,0,0,12,0,0,4,0,0,0,4]
private def t0Part7 : Array ℕ := #[0,2,0,0,0,0,0,0,4,0,8,0,4,0,0,0,0,0,0,4,0,0,4,0,4,0,0,0,0,0,4,0]
private def t0Part8 : Array ℕ := #[6,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0,4,4,0,0,4,0,4,0,0,0]
private def t0Part9 : Array ℕ := #[12,2,0,0,4,0,4,0,0,0,0,0,4,0,4,0,0,0,0,4,0,0,0,0,12,0,0,0,
    0,4,0,0]
private def t0Part10 : Array ℕ := #[0,0,0,0,10,0,4,0,4,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,
    8,0,0,4]
private def t0Part11 : Array ℕ := #[0,0,8,0,0,0,4,0,0,2,0,0,0,0,0,0,2,4,0,0,8,0,0,0,4,4,0,0,0,4,0,0]
private def t0Part12 : Array ℕ := #[12,0,4,0,0,0,0,0,4,4,4,0,0,0,0,0,2,0,0,4,4,0,0,0,0,0,0,0,
    0,0,4,0]
private def t0Part13 : Array ℕ := #[8,4,0,0,0,0,0,4,0,0,4,0,0,0,0,0,12,0,0,0,0,0,4,0,0,2,0,0,
    0,0,0,0]
private def t0Part14 : Array ℕ := #[0,4,4,0,0,4,0,0,0,0,0,0,0,0,0,4,8,0,4,0,12,0,0,0,8,0,0,0,
    0,0,4,0]
private def t0Part15 : Array ℕ := #[0,0,0,0,2,0,8,0,0,4,0,0,8,0,0,0,8,0,0,0,0,0,0,0,0,0,0,4,4,0,0,0]
private def t0Part16 : Array ℕ := #[8,0,4,0,0,0,0,0,0,0,8,0,4,0,0,0,0,2,0,4,0,4,0,0,0,4,4,0,0,0,0,0]
private def t0Part17 : Array ℕ := #[0,0,0,0,0,0,0,0,4,0,4,0,4,0,8,0,0,0,0,0,8,0,0,0,4,0,0,0,0,0,0,2]
private def t0Part18 : Array ℕ := #[14,0,0,4,0,0,0,0,4,0,0,0,4,0,0,4,0,4,0,0,0,0,4,4,4]
private def t0 (n : ℕ) : ℕ := ((#[t0Part0,t0Part1,t0Part2,t0Part3,t0Part4,t0Part5,t0Part6,
    t0Part7,t0Part8,t0Part9,
    t0Part10,t0Part11,t0Part12,t0Part13,t0Part14,t0Part15,t0Part16,t0Part17,t0Part18] : Array
      (Array ℕ))[n/32]!).getD (n%32) 0
private def t1Part0 : Array ℕ := #[1,0,2,2,2,0,2,0,2,2,0,0,4,2,0,0,4,0,4,0,0,0,0,0,6,0,2,2,0,2,0,2]
private def t1Part1 : Array ℕ := #[4,0,0,0,6,0,0,2,0,2,0,0,0,0,2,2,6,0,2,0,4,0,6,0,0,0,2,0,0,0,2,0]
private def t1Part2 : Array ℕ := #[4,0,0,0,0,2,0,2,8,2,0,2,0,0,6,0,0,4,2,0,0,0,0,2,0,0,0,0,2,2,2,0]
private def t1Part3 : Array ℕ := #[8,0,2,0,2,0,0,0,6,0,0,0,8,0,0,0,0,0,0,0,4,4,4,0,0,0,0,2,4,0,0,2]
private def t1Part4 : Array ℕ := #[6,0,0,2,0,0,0,0,0,0,2,2,0,2,2,0,10,0,2,2,0,0,2,2,0,0,0,0,8,0,0,0]
private def t1Part5 : Array ℕ := #[0,0,6,2,4,0,0,0,0,2,0,0,0,0,6,0,0,4,0,2,0,0,0,0,2,0,6,0,4,0,0,0]
private def t1Part6 : Array ℕ := #[10,2,0,0,2,2,0,0,2,0,4,0,0,0,0,2,6,0,0,0,0,2,0,0,10,0,0,2,
    0,0,0,0]
private def t1Part7 : Array ℕ := #[0,2,0,0,0,0,0,0,6,2,8,0,4,0,0,2,0,0,2,4,0,0,6,0,6,0,0,0,0,0,2,0]
private def t1Part8 : Array ℕ := #[6,2,0,0,0,4,2,0,0,0,0,0,0,2,0,0,0,0,0,0,4,2,2,4,0,0,6,0,4,0,0,0]
private def t1Part9 : Array ℕ := #[12,0,0,0,4,0,2,0,0,0,0,2,4,0,2,4,0,0,0,0,0,0,0,2,10,0,0,0,
    0,0,0,0]
private def t1Part10 : Array ℕ := #[0,0,0,0,10,2,2,0,6,0,0,2,0,0,4,0,0,0,4,0,0,0,0,0,0,0,4,0,
    8,2,0,6]
private def t1Part11 : Array ℕ := #[0,2,4,0,0,0,2,0,0,0,0,2,0,0,0,0,4,4,0,0,8,0,0,0,6,2,0,0,0,2,0,0]
private def t1Part12 : Array ℕ := #[10,0,2,0,0,0,0,0,2,2,2,0,0,2,0,0,4,0,0,2,4,0,0,0,0,2,0,0,
    0,0,4,0]
private def t1Part13 : Array ℕ := #[8,2,0,0,0,0,4,4,0,0,6,0,0,0,0,0,14,0,0,0,0,0,6,2,0,2,0,2,
    0,0,4,0]
private def t1Part14 : Array ℕ := #[0,0,4,0,0,2,0,0,0,0,0,0,0,2,0,0,6,0,2,0,12,0,0,0,4,0,0,0,
    0,0,2,0]
private def t1Part15 : Array ℕ := #[0,0,0,0,2,0,8,2,0,2,0,2,8,0,0,0,6,0,0,2,0,4,0,0,0,0,0,4,4,2,0,0]
private def t1Part16 : Array ℕ := #[6,0,2,0,0,0,0,4,0,0,8,0,4,0,0,0,0,0,0,4,0,2,0,0,0,2,2,0,0,2,4,0]
private def t1Part17 : Array ℕ := #[0,0,0,2,0,0,0,0,6,0,2,0,4,0,8,0,0,0,0,0,8,0,0,0,6,0,0,0,0,0,0,0]
private def t1Part18 : Array ℕ := #[14,2,2,2,0,0,0,0,6,0,0,2,4,0,0,2,0,0,0,0,0,0,2,0,6]
private def t1 (n : ℕ) : ℕ := ((#[t1Part0,t1Part1,t1Part2,t1Part3,t1Part4,t1Part5,t1Part6,
    t1Part7,t1Part8,t1Part9,
    t1Part10,t1Part11,t1Part12,t1Part13,t1Part14,t1Part15,t1Part16,t1Part17,t1Part18] : Array
      (Array ℕ))[n/32]!).getD (n%32) 0
private def tab (b : Bool) := if b then t1 else t0
set_option maxHeartbeats 1800000 in
-- The two integral-root tests use 81 abscissae at every degree.
private lemma totals (b : Bool) (i : I) : reps b i.val=tab b i.val := by
  rw [rc _ _ (by omega)]; let a:Fin 25:=⟨i.val/25,by omega⟩
  let j:Fin 25:=⟨i.val%25,Nat.mod_lt _ (by decide)⟩
  have e : i.val=25*a.val+j.val := by dsimp [a,j]; omega
  rw [e]; exact (by decide +kernel : ∀ (b:Bool) (a j:Fin 25),let n:=25*a.val+j.val
    n≤600 → total b n=tab b n) b a j (by rw [←e]; omega)
private def triple (i : I) := (vals i.val,t0 i.val,t1 i.val)
private lemma tk : kind=triple := by
  funext i; unfold kind triple; rw [coeffEta _ (by omega),totals false i,totals true i]; rfl
end
end PersiflageEta
open PersiflageEta

set_option maxHeartbeats 1700000 in
-- Root counts cover every residue at each prime through 600.
/-- **Cubic splitting and level-twenty-three eta coefficients through six hundred.**
For $f=q\prod_{j\ge1}(1-q^j)(1-q^{23j})=\sum a_nq^n$, let $r_0(n),r_1(n)$ count
integer representations by $x^2+xy+6y^2$ and $2x^2+xy+3y^2$, respectively. Then
$2a_n=r_0(n)-r_1(n)$ for every $0\le n\le600$. At each prime $p\le600$, $a_p$ is one
less than the number of roots of $X^3-X+1$ over $\mathbb F_p$. The four possibilities for
$(a_p,r_0(p),r_1(p))$ are $(0,0,0),(-1,0,2),(2,4,0),(1,2,0)$, with counts
$55,39,14,1$ and least primes $5,2,59,23$, respectively.

Source: Frank Calegari, *Persiflage: Math Blog Posts*,
[§89, “Who proved it first?” (26 April 2017),
pp. 178–179](https://www.math.uchicago.edu/~fcale/papers/blog.pdf#page=178). -/
public theorem cubic_splitting_and_level_twenty_three_eta_coefficients_through_six_hundred :
    (∀ n:I,2*PowerSeries.coeff n.val eta=(reps false n.val:ℤ)-(reps true n.val:ℤ)) ∧
    (∀ p:I,p.val.Prime → PowerSeries.coeff p.val eta=((cubic p.val).card:ℤ)-1) ∧
    (∀ j:Fin 4,(Finset.univ.filter fun p:I => p.val.Prime ∧ kind p=types j).card=counts j) ∧
    (∀ j:Fin 4,∃ p:I,p.val.Prime ∧ p.val=first j ∧ kind p=types j ∧
      ∀ q:I,q.val.Prime → kind q=types j → p.val≤q.val) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro n; rw [coeffEta _ (by omega),totals false n,totals true n]; revert n; decide +kernel
  · intro p; rw [coeffEta _ (by omega)]; revert p; decide +kernel
  all_goals rw [tk]; decide +kernel
end MetaMathlibExt
