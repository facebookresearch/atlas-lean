/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Which two erased phase reads can hide an aperiodic fixed-weight tape? -/

@[expose] public section
namespace PhaseMask
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Moving a support translates every marked coordinate by the same displacement.**
The finite support lives in an additive commutative group. A cyclic tape uses positions modulo
its length. A move keeps every mark; erasures, when considered, affect the observations only.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies coordinate queries.
The support translation register is local. Defined here. -/
def move (k : G) (S : Finset G) := S.image (fun x => x + k)

private theorem moved (S : Finset G) (k x : G) : x + k ∈ move k S ↔ x ∈ S := by simp [move]
private theorem count (S : Finset G) (k : G) : (move k S).card = S.card :=
  card_image_of_injective _ (add_left_injective k)
private theorem commute (S : Finset G) (k t : G) : move t (move k S) = move k (move t S) := by
  simp only [move,image_image]; congr 1; funext x; simp [add_right_comm]
private theorem moment (S : Finset G) (k : G) : (∑ x ∈ move k S,x) = (∑ x ∈ S,x) + S.card • k := by
  rw [move,sum_image (add_left_injective k).injOn]; simp [sum_add_distrib]

omit [AddCommGroup G] in
private theorem exchange {S T : Finset G} {a b : G} (ne : a ≠ b) (card : S.card = T.card)
    (diff : S ≠ T) (obs : ∀ x, x ≠ a → x ≠ b → (x ∈ S ↔ x ∈ T)) :
    ∃ R : Finset G, a ∉ R ∧ b ∉ R ∧
      ((S = insert a R ∧ T = insert b R) ∨ (S = insert b R ∧ T = insert a R)) := by
  let R:=(S.erase a).erase b
  have aa : a ∉ R := by simp [R]
  have bb : b ∉ R := by simp [R]
  have extend (U : Finset G) (same : ∀ x, x ≠ a → x ≠ b → (x ∈ S ↔ x ∈ U)) :
      U = (if a ∈ U then {a} else ∅) ∪ ((if b ∈ U then {b} else ∅) ∪ R) := by
    ext x; by_cases xa : x = a <;> by_cases xb : x = b <;>
      by_cases h : a ∈ U <;> by_cases j : b ∈ U <;>
      simp_all [R]
  have s:=extend S (fun _ _ _ => Iff.rfl); have t:=extend T obs; refine ⟨R,aa,bb,?_⟩
  by_cases sa : a ∈ S <;> by_cases sb : b ∈ S <;> by_cases ta : a ∈ T <;> by_cases tb : b ∈ T <;>
    simp only [sa,sb,ta,tb,↓reduceIte,singleton_union,empty_union] at s t <;>
    rw [s,t] at card diff ⊢ <;>
    simp only [card_insert_of_notMem,aa,bb,mem_insert,ne,false_or,not_false_eq_true] at card <;>
    first | omega | contradiction | tauto

private def strip (a k : G) (n : ℕ) := (range n).image (fun j => a + j • k)
private theorem size (a k : G) {n : ℕ} (hn : n ≤ addOrderOf k) : (strip a k n).card = n := by
  unfold strip; rw [card_image_of_injOn,card_range]; intro i hi j hj eq
  apply nsmul_injOn_Iio_addOrderOf (x:=k) (lt_of_lt_of_le (mem_range.mp hi) hn)
    (lt_of_lt_of_le (mem_range.mp hj) hn) (add_left_cancel eq)

private theorem slide (a k : G) (n : ℕ) :
    insert a (move k (strip a k n)) = insert (a + n • k) (strip a k n) := by
  induction n with
  | zero => simp [move,strip]
  | succ n ih =>
    have grow (m : ℕ) : strip a k (m + 1) = insert (a + m • k) (strip a k m) := by
      simp [strip,range_add_one]
    rw [grow]; simp only [move,image_insert] at ih ⊢
    rw [insert_comm a,ih]; simp [succ_nsmul,add_assoc]

private theorem ringClosed [Finite G] (x k : G) :
    move k (strip x k (addOrderOf k)) = strip x k (addOrderOf k) := by
  apply eq_of_subset_of_card_le _ (count _ _).ge
  rintro t ht; obtain ⟨y,hy,rfl⟩:=mem_image.mp ht; obtain ⟨j,_,rfl⟩:=mem_image.mp hy
  let L:=addOrderOf k
  have eq : ((j + 1) % L) • k = (j + 1) • k := nsmul_eq_nsmul_iff_modEq.mpr (by simp [Nat.ModEq,L])
  exact mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos k)),
    by rw [eq,succ_nsmul]; abel⟩

private theorem stable {U : Finset G} {k : G} (h : move k U = U) (x : G) (i : ℕ) :
    x + i • k ∈ U ↔ x ∈ U := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ_nsmul,←add_assoc]; exact (h ▸ moved U k (x + i • k)).trans ih

private theorem bulk [Fintype G] (a k : G) (q : ℕ) (cap : q * addOrderOf k < Fintype.card G) :
    ∃ U : Finset G, U.card = q * addOrderOf k ∧ move k U = U ∧
      Disjoint U (strip a k (addOrderOf k)) := by
  let L:=addOrderOf k; have pos:=addOrderOf_pos k
  induction q with
  | zero => exact ⟨∅,by simp,by simp [move],by simp⟩
  | succ q ih =>
    obtain ⟨U,sz,inv,off⟩:=ih (by rw [Nat.succ_mul] at cap; omega)
    let E:=U ∪ strip a k L
    have card : E.card = (q + 1) * L := by
      dsimp only [E]; rw [card_union_of_disjoint off,sz,size a k le_rfl,Nat.succ_mul]
    have existsX : ∃ x : G, x ∉ E := by
      by_contra! all
      have full : E = univ := eq_univ_of_forall all
      rw [full,card_univ] at card; exact (Nat.ne_of_lt cap) card.symm
    obtain ⟨x,hx⟩:=existsX; let V:=strip x k L
    have unions (A B : Finset G) : move k (A ∪ B) = move k A ∪ move k B := image_union ..
    have closed : move k E = E := by rw [show E = U ∪ strip a k L from rfl,unions,inv,ringClosed]
    have dis : Disjoint V E := by
      apply disjoint_left.mpr; intro y hy he; obtain ⟨t,_,rfl⟩:=mem_image.mp hy
      exact hx ((stable closed x t).mp he)
    refine ⟨V ∪ U,?_,?_,?_⟩
    · rw [card_union_of_disjoint (dis.mono_right subset_union_left),
        size x k le_rfl,sz,Nat.succ_mul]; omega
    · rw [unions,inv]; change move k (strip x k L) ∪ U = _; rw [ringClosed]
    · exact disjoint_union_left.mpr ⟨dis.mono_right subset_union_right,off⟩

private theorem build [Fintype G] (a b k : G) (h : ℕ) (cap : h < Fintype.card G) (ne : a ≠ b)
    (endAt : b = a + h • k) : ∃ S : Finset G, S.card = h ∧ (∀ t, move t S = S → t = 0) ∧
      ∀ x, x ≠ a → x ≠ b → (x ∈ S ↔ x ∈ move k S) := by
  let L:=addOrderOf k; have pos : 0 < L := addOrderOf_pos k; let r:=h % L
  have rem : r • k = h • k := nsmul_eq_nsmul_iff_modEq.mpr (by simp [r,L,Nat.ModEq])
  have nz : 0 < r := by
    by_contra! z; have e : r = 0 := by omega
    rw [e,zero_nsmul] at rem; rw [←rem,add_zero] at endAt; exact ne endAt.symm
  have lt : r < L := Nat.mod_lt _ pos
  have div:=Nat.mod_add_div h L
  obtain ⟨U,sz,inv,off⟩:=bulk a k (h / L) (by change h / L * L < _; rw [Nat.mul_comm]; omega)
  let F:=strip a k r
  have sub : F ⊆ strip a k L := image_subset_image (range_mono lt.le)
  have aF : a ∈ F := mem_image.mpr ⟨0,mem_range.mpr nz,by simp⟩
  have miss : a ∉ move k F := by
    rintro hh; obtain ⟨y,hy,hY⟩:=mem_image.mp hh; obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
    have zero : (j + 1) • k = 0 := by
      rw [succ_nsmul]; apply add_left_cancel (a:=a); simpa [add_assoc] using hY
    have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
    have ord:=Nat.le_of_dvd (by omega : 0 < j + 1) dvd
    have jl:=mem_range.mp hj; omega
  let S:=U ∪ F
  have mv : move k S = U ∪ move k F := by simp only [S,move,image_union] at *; rw [inv]
  have shape : insert a (move k S) = insert b S := by
    have eq:=slide a k r; rw [rem,←endAt] at eq
    rw [mv]; dsimp only [S]; ext x; have hh:=Finset.ext_iff.mp eq x
    simp only [mem_insert,mem_union] at hh ⊢; tauto
  have oa : a ∈ S := mem_union_right _ aF
  have om : a ∉ move k S := by
    rw [mv,mem_union]; exact not_or.mpr ⟨fun j => disjoint_left.mp off j (sub aF),miss⟩
  have only x (yes : x ∈ S) (no : x ∉ move k S) : x = a := by
    have h:=Finset.ext_iff.mp shape x; simp only [mem_insert] at h
    exact (h.mpr (Or.inr yes)).resolve_right no
  refine ⟨S,?_,?_,?_⟩
  · rw [card_union_of_disjoint (off.mono_right sub),sz,size a k lt.le]
    change h / L * L + h % L = h; rw [Nat.mul_comm,Nat.add_comm]; exact div
  · intro t fixed; have still : move t (move k S) = move k S := by rw [commute,fixed]
    have yes : a + t ∈ S := fixed ▸ (moved S t a).mpr oa
    have no : a + t ∉ move k S := fun h => om ((still ▸ moved (move k S) t a).mp h)
    exact add_left_cancel (a:=a) (by simpa using only _ yes no)
  · intro x xa xb; have h:=Finset.ext_iff.mp shape x; simpa [xa,xb] using h.symm

/-- **Signed population shifts characterize primitive rivals at two erased reads.**
A binary template occupies $h$ sites of a finite additive commutative position group,
with at least two marked and two unmarked sites. Fix two distinct erased coordinates and a
nonzero candidate translation. Some support of exactly that weight has no nonidentity
translation symmetry yet agrees with its translate at every retained site exactly when
translating one erased site by $h$ copies of the displacement gives the other, in either
order. The test allows a shift with multiple orbits and requires an actual primitive support.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies coordinate queries.
The erased-phase test and attaining support are local. Proved here. -/
theorem hidden {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] (a b k : G) (h : ℕ)
    (ne : a ≠ b) (step : k ≠ 0) (mass : 2 ≤ h ∧ h + 2 ≤ Fintype.card G) :
    (∃ S : Finset G, S.card = h ∧ (∀ t, move t S = S → t = 0) ∧
      ∀ x, x ≠ a → x ≠ b → (x ∈ S ↔ x ∈ move k S)) ↔
      b = a + h • k ∨ a = b + h • k := by
  constructor
  · rintro ⟨S,sz,prim,obs⟩; have diff : S ≠ move k S := fun e => step (prim _ e.symm)
    obtain ⟨R,ra,rb,alt⟩:=exchange ne (count S k).symm diff obs
    have eq:=moment S k; rw [sz] at eq
    rcases alt with ⟨hs,ht⟩|⟨hs,ht⟩ <;> rw [ht,hs,sum_insert ra,sum_insert rb] at eq
    · left; apply add_right_cancel (b:=∑ x ∈ R,x); rw [eq]; abel
    · right; apply add_right_cancel (b:=∑ x ∈ R,x); rw [eq]; abel
  · rintro (e|e)
    · exact build a b k h (by omega) ne e
    · obtain ⟨S,sz,pr,obs⟩:=build b a k h (by omega) ne.symm e
      exact ⟨S,sz,pr,fun x xa xb => obs x xb xa⟩


private theorem multiple {n : ℕ} (h d : ℕ) :
    (∃ k : ZMod n, h • k = (d : ZMod n)) ↔ n.gcd h ∣ d := by
  constructor
  · rintro ⟨k,eq⟩; let g:=n.gcd h
    let F:=ZMod.castHom (Nat.gcd_dvd_left n h) (ZMod g)
    have eh : (h : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.gcd_dvd_right ..)
    have a:=congrArg F eq; rw [nsmul_eq_mul,map_mul,map_natCast,map_natCast,eh,zero_mul] at a
    exact (ZMod.natCast_eq_zero_iff ..).mp a.symm
  · rintro ⟨t,eq⟩; refine ⟨(n.gcdB h : ZMod n) * t,?_⟩
    have bez:=congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab n h)
    push_cast at bez; rw [ZMod.natCast_self,zero_mul,zero_add] at bez
    rw [eq,Nat.cast_mul,nsmul_eq_mul,bez]; ring

/-- **The hole separation determines whether any nonzero phase can escape the retained reads.**
On a circular binary tape of positive length $n$, erase positions zero and $d$, where
$0<d<n$. Fix a weight $h$ with at least two ones and two zeros. Some primitive template of
that weight has indistinguishable phases at all the other positions exactly when the greatest
common divisor of $n$ and $h$ divides $d$. The comparison is between two distinct translations
of the same known template, not between two unrelated words with erased entries.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies queries at specified
input sites. The cyclic erasure criterion is local. Proved here. -/
theorem spacing {n : ℕ} [NeZero n] (h d : ℕ) (dd : 0 < d ∧ d < n) (hh : 2 ≤ h ∧ h + 2 ≤ n) :
    (∃ k : ZMod n, k ≠ 0 ∧ ∃ S : Finset (ZMod n), S.card = h ∧ (∀ t, move t S = S → t = 0) ∧
      ∀ x, x ≠ 0 → x ≠ (d : ZMod n) → (x ∈ S ↔ x ∈ move k S)) ↔ n.gcd h ∣ d := by
  have dn : (d : ZMod n) ≠ 0 := by
    intro eq; have dv:=(ZMod.natCast_eq_zero_iff d n).mp eq
    exact (Nat.not_le_of_gt dd.2) (Nat.le_of_dvd dd.1 dv)
  have mass : 2 ≤ h ∧ h + 2 ≤ Fintype.card (ZMod n) := by simpa using hh
  rw [←multiple h d]; constructor
  · rintro ⟨k,step,v⟩; have alt:=(hidden 0 (d : ZMod n) k h dn.symm step mass).mp v
    rcases alt with a|b
    · exact ⟨k,by simpa using a.symm⟩
    · refine ⟨-k,?_⟩; rw [nsmul_eq_mul,mul_neg]
      rw [nsmul_eq_mul] at b; linear_combination b
  · rintro ⟨k,eq⟩; have step : k ≠ 0 := by intro z; rw [z,nsmul_zero] at eq; exact dn eq.symm
    exact ⟨k,step,(hidden 0 (d : ZMod n) k h dn.symm step mass).mpr (.inl (by simpa using eq.symm))⟩

end PhaseMask
