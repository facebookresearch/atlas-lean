/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.Primorial
public import MathlibExt.NumberTheory.OrderOfTwoMulCoprime
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LenstraSigns
open Subgroup Finset
private lemma halves {G : Type*} [Group G] [Finite G] (x y : G) (hy : orderOf y = 2) :
    y ∈ zpowers x ↔ 2 ∣ orderOf x ∧ x^(orderOf x/2)=y := by
  constructor
  · intro h; let e := finEquivZPowers (isOfFinOrder_of_finite x)
    obtain ⟨k,hk⟩ := e.surjective ⟨y,h⟩
    have eq : x^k.val=y := congrArg Subtype.val hk
    have pow2 : y^2=1 := hy ▸ pow_orderOf_eq_one y
    have dv : orderOf x ∣ 2*k.val := orderOf_dvd_of_pow_eq_one (by rw [mul_comm,pow_mul,eq,pow2])
    obtain ⟨v,hv⟩ := dv
    have kpos : k.val≠0 := by intro z; rw [z,pow_zero] at eq; rw [←eq,orderOf_one] at hy; omega
    have vt : v<2 := by
      by_contra! nz; have hle := Nat.mul_le_mul_left (orderOf x) nz; have := k.isLt; omega
    have q : 2*k.val=orderOf x := by interval_cases v <;> simp_all
    exact ⟨⟨k.val,q.symm⟩,by rwa [←q,Nat.mul_div_cancel_left _ (by decide)]⟩
  · rintro ⟨_,eq⟩; rw [←eq]; exact npow_mem_zpowers ..
private lemma signedSize {G : Type*} [CommGroup G] [Finite G] [DecidableEq G] (x y : G)
    (hy : orderOf y = 2) :
    Nat.card ↥(zpowers y ⊔ zpowers x) = if 2 ∣ orderOf x ∧ x^(orderOf x/2)=y then
      orderOf x else 2*orderOf x := by
  classical
  let A := zpowers x; let B := zpowers y
  by_cases h : y ∈ A
  · have z := (halves x y hy).mp h
    rw [ite_eq_left z,sup_eq_right.mpr (zpowers_le_of_mem h),Nat.card_zpowers]
  · have notHalf := fun t => h ((halves x y hy).mpr t)
    rw [ite_eq_right notHalf]
    have ii : A ⊓ B = ⊥ := by
      apply le_antisymm _ bot_le; intro a ha
      obtain ⟨k,hk⟩ := (finEquivZPowers (isOfFinOrder_of_finite y)).surjective ⟨a,ha.2⟩
      have eq : y^k.val=a := congrArg Subtype.val hk
      have bd : k.val<2 := hy ▸ k.isLt
      rcases (show k.val=0 ∨ k.val=1 by omega) with z|z
      · simp [←eq,z]
      · exact (h (by simpa [←eq,z] using ha.1)).elim
    have a := A.relIndex_mul_card B; rw [ii] at a
    have ri : A.relIndex B=2 := by simpa [A,B,Nat.card_zpowers,hy] using a
    have t := A.relIndex_mul_card (B ⊔ A); rw [inf_eq_left.mpr le_sup_right] at t
    rw [Subgroup.relIndex_sup_right,ri] at t; simpa [A,B,Nat.card_zpowers] using t.symm
public abbrev I := Fin 45
public def primeAt (i : I) : ℕ := (#[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,
    79,83,89,97,101,103,107,109,
    113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199] : Array ℕ).getD i.val 3
public def ord (i : I) : ℕ := (#[2,4,3,10,12,8,18,11,28,5,36,20,14,23,52,58,60,66,35,9,39,82,
    11,48,100,51,106,36,28,7,
    130,68,138,148,15,52,162,83,172,178,180,95,96,196,99] : Array ℕ).getD i.val 1
private lemma facts : ∀ i : I, (primeAt i).Prime ∧ Odd (primeAt i) ∧ 2 < primeAt i := by
  decide +kernel
private lemma cover : ∀ n : Fin 200, n.val.Prime → 2<n.val → ∃ i : I, primeAt i=n.val := by
  decide +kernel
private def two (n : ℕ) (h : Odd n) : (ZMod n)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr h)
public def H (n : ℕ) (h : Odd n) := zpowers (-1 : (ZMod n)ˣ) ⊔ zpowers (two n h)
private lemma negOrder (n : ℕ) (odd : Odd n) (hn : 2 < n) : orderOf (-1 : (ZMod n)ˣ) = 2 := by
  let _ : NeZero n := ⟨by omega⟩
  apply (orderOf_eq_iff (by decide : 0<2)).mpr
  refine ⟨by simp,?_⟩; intro k lo hi; have eq : k=1 := by omega
  rw [eq,pow_one]; intro h; have e := congrArg Units.val h
  have h1 : (1 : ZMod n) ≠ 0 := by have : Fact (1<n) := ⟨by omega⟩; exact one_ne_zero
  exact ZMod.ne_neg_self odd h1 (by simpa using e.symm)
private lemma cardH (n : ℕ) (odd : Odd n) (hn : 2 < n) :
    Nat.card (H n odd) = let l := orderOf (2 : ZMod n)
      if 2 ∣ l ∧ (2 : ZMod n)^(l/2) = -1 then l else 2*l := by
  let _ : NeZero n := ⟨by omega⟩
  have o : orderOf (two n odd) = orderOf (2 : ZMod n) := (orderOf_units (y := two n odd)).symm
  rw [H,signedSize _ _ (negOrder n odd hn),o]; congr 1
  apply propext; simp only [and_congr_right_iff]; intro _; constructor
  · intro eq; exact congrArg Units.val eq
  · intro eq; exact Units.ext eq
private lemma evalOrd (i : I) : orderOf (2 : ZMod (primeAt i)) = ord i := by
  have t := (by decide +kernel : ∀ i : I, 0<ord i ∧ (2 : ZMod (primeAt i))^ord i=1 ∧
    ∀ k : Fin (ord i), 0<k.val → (2 : ZMod (primeAt i))^k.val ≠ 1) i
  exact (orderOf_eq_iff t.1).mpr ⟨t.2.1,fun k l h => t.2.2 ⟨k,l⟩ h⟩
public def joint (i j : I) := Nat.lcm (ord i) (ord j)
public def sameDepth (i j : I) : Bool := decide (2 ∣ ord i ∧ 2 ∣ ord j ∧
  (ord i).factorization 2 = (ord j).factorization 2)
private def sizeH (i j : I) := if sameDepth i j then joint i j else 2*joint i j
private def indexH (i j : I) := ((primeAt i-1)*(primeAt j-1))/sizeH i j
public noncomputable def index (i j : I) := ((primeAt i-1)*(primeAt j-1))/Nat.card (H
    (primeAt i*primeAt j)
  ((facts i).2.1.mul (facts j).2.1))
public def localFull (i : I) := Nat.card (H (primeAt i) (facts i).2.1) = primeAt i-1
private def loc (i : I) := (if 2 ∣ ord i then ord i else 2*ord i) = primeAt i-1
private instance locDec (i : I) : Decidable (loc i) := by unfold loc; infer_instance
private lemma local_eq (i : I) : localFull i ↔ loc i := by
  rw [localFull,cardH _ _ (facts i).2.2,evalOrd]; exact (by decide +kernel : ∀ i : I,
    ((if 2 ∣ ord i ∧ (2 : ZMod (primeAt i))^(ord i/2) = -1 then ord i else 2*ord i) = primeAt
      i-1) ↔ loc i) i
private def cmp (i j : I) := 2 ∣ joint i j ∧ (2 : ZMod (primeAt i*primeAt j))^(joint i j/2) = -1
private instance cmpDec (i j : I) : Decidable (cmp i j) := by unfold cmp; infer_instance
private lemma pairSize (i j : I) (h : primeAt i < primeAt j) :
    Nat.card (H (primeAt i*primeAt j) ((facts i).2.1.mul (facts j).2.1)) = sizeH i j := by
  have co := (Nat.coprime_primes (facts i).1 (facts j).1).mpr h.ne
  rw [cardH _ _ (by nlinarith [(facts i).2.2,(facts j).2.2]),
    MetaMathlibExt.orderOf_two_mul_coprime (facts i).2.1 (facts j).2.1 co,evalOrd,evalOrd]
  have e := (by decide +kernel : ∀ i j : I, primeAt i<primeAt j → (cmp i j ↔ sameDepth i j)) i j h
  change (if cmp i j then _ else _) = if sameDepth i j then _ else _; simp [e,joint]
private lemma idx_eq (i j : I) (h : primeAt i < primeAt j) : index i j = indexH i j := by
  unfold index indexH; rw [pairSize i j h]
public def pairs : Finset (I × I) := Finset.univ.filter (fun t => primeAt t.1 < primeAt t.2)
public noncomputable def full : Finset (I × I) := by
  classical exact pairs.filter (fun t => index t.1 t.2 = 1)
public noncomputable def obstructed : Finset (I × I) := by
  classical exact pairs.filter (fun t => localFull t.1 ∧ localFull t.2 ∧ 1 < index t.1 t.2)
private def obstruct (i j : I) := loc i ∧ loc j ∧ 1 < indexH i j
private instance obDec (i j : I) : Decidable (obstruct i j) := by unfold obstruct; infer_instance
private def bounds (i j : I) := indexH i j ≤ 252 ∧ (indexH i j=252 ↔ primeAt i=113 ∧
    primeAt j=127) ∧
  (obstruct i j → 33 ≤ primeAt i*primeAt j ∧ (primeAt i*primeAt j=33 ↔ primeAt i=3 ∧ primeAt j=11) ∧
    indexH i j ≤ 60 ∧ (indexH i j=60 ↔ primeAt i=61 ∧ primeAt j=181))
private instance bDec (i j : I) : Decidable (bounds i j) := by unfold bounds; infer_instance
private lemma extrema (i j : I) (h : primeAt i < primeAt j) : bounds i j :=
  (by decide +kernel : ∀ i j : I, primeAt i < primeAt j → bounds i j) i j h
private lemma enumerated : full.card=248 ∧ obstructed.card=217 := by
  have f : full = pairs.filter (fun t => indexH t.1 t.2=1) := by
    unfold full; apply filter_congr; intro t h; have lt := (mem_filter.mp h).2; rw [idx_eq _ _ lt]
  have o : obstructed = pairs.filter (fun t => obstruct t.1 t.2) := by
    classical
    unfold obstructed; apply filter_congr; intro t h; have lt := (mem_filter.mp h).2
    simp [idx_eq _ _ lt,local_eq,obstruct]
  rw [f,o]; decide +kernel
public lemma primeOdd (i : I) : Odd (primeAt i) := (facts i).2.1
end LenstraSigns
open LenstraSigns

/-- **Signed powers of two on products of primes through 199.**
The table `primeAt` reaches every odd prime up to $199$; each of its entries is an odd prime
$p$, and the table `ord` gives the order $\mathrm{ord}_p 2$ of $2$ modulo $p$. For two table
primes $p<q$ (there are $990$ such pairs) let $H$ be the subgroup of
$(\mathbb Z/pq\mathbb Z)^\times$ generated by $-1$ and $2$, and let the index be
$(p-1)(q-1)/|H|$ (division of natural numbers). Then $|H|$ is
$\mathrm{lcm}(\mathrm{ord}_p 2,\mathrm{ord}_q 2)$ when both orders are even with the same
power of $2$, and twice that lcm otherwise. The index is $1$ at $248$ pairs. Another $217$
pairs have full images at both primes (modulo each of $p$ and $q$, $-1$ and $2$ generate all
units) and index greater than $1$; for every such pair,
$pq\ge33$ with equality only at $3\cdot11$, and the index is at most $60$ with equality
only at $61\cdot181$. For every pair the index is at most $252$, with equality only at
$113\cdot127$. The index is $2$ at $3\cdot11$ and $60$ at $61\cdot181$.

Source: H. W. Lenstra, Jr., *Euclidean Number Fields 3*, Math. Intelligencer 2 (1980),
[(13) and the unit-image index, pp. 101–102](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1980f/art.pdf#page=3).
Lenstra describes the local images of the units $\pm2^j$ of $\mathbb Z[1/2]$; the
simultaneous sign test and the finite index extrema are derived here. -/
public theorem signed_powers_of_two_on_products_of_primes_through_199 :
    (∀ n : ℕ, n.Prime → 2<n → n≤199 → ∃ i : I, primeAt i=n) ∧
    (∀ i : I, (primeAt i).Prime ∧ Odd (primeAt i) ∧ ord i = orderOf (2 : ZMod (primeAt i))) ∧
      pairs.card=990 ∧ full.card=248 ∧ obstructed.card=217 ∧
    (∀ i j : I, primeAt i<primeAt j →
      joint i j=Nat.lcm (orderOf (2 : ZMod (primeAt i))) (orderOf (2 : ZMod (primeAt j))) ∧
      Nat.card (H (primeAt i*primeAt j) ((primeOdd i).mul (primeOdd j))) =
        (if sameDepth i j then joint i j else 2*joint i j) ∧
      index i j≤252 ∧ (index i j=252 ↔ primeAt i=113 ∧ primeAt j=127) ∧
      (localFull i ∧ localFull j ∧ 1 < index i j →
        33≤primeAt i*primeAt j ∧ (primeAt i*primeAt j=33 ↔ primeAt i=3 ∧ primeAt j=11) ∧
        index i j≤60 ∧ (index i j=60 ↔ primeAt i=61 ∧ primeAt j=181))) ∧
    index 0 3=2 ∧ index 16 40=60 := by
  refine ⟨fun n p lo hi => cover ⟨n,by omega⟩ p lo,fun i => ⟨(facts i).1,(facts i).2.1,
    (evalOrd i).symm⟩,
    by decide +kernel,enumerated.1,enumerated.2,?_,?_,?_⟩
  · intro i j h; rw [evalOrd,evalOrd,pairSize i j h,idx_eq i j h,local_eq,local_eq]
    exact ⟨rfl,rfl,extrema i j h⟩
  all_goals rw [idx_eq _ _ (by decide)]; decide +kernel
end MetaMathlibExt
