/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Nonadaptive calibration of one waived peak with priced interval endpoints -/

@[expose] public section
namespace PeakAudit
open Finset

/-- **The signature distance counts ordinary interval sums that distinguish two peak sites.**
Subtract the known baseline from every ordinary seek. A single positive excess
appears in precisely the tickets containing its site; the null model has the
empty signature. For equal positive excess sizes, disagreements are exactly
the tickets belonging to one of the two finite signatures but not both.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape moves. The ordinary interval audit is local. Defined here. -/
def gap (S T : Finset Nat) := (S \ T).card + (T \ S).card

private theorem parity (S T : Finset Nat) :
    gap S T + 2*(S∩T).card=S.card+T.card := by
  have a:=card_sdiff_add_card_inter S T; have b:=card_sdiff_add_card_inter T S
  rw [inter_comm T S] at b; dsimp [gap]; omega

private theorem pref (m x : Nat) (h : x ≤ m) : range x ⊆ range m := range_mono h
private def code (m x : Nat) := if x≤m then range x else range m \ range (x-m)
private theorem membership (m x k : Nat) :
    k ∈ code m x ↔ k<m ∧ k<x ∧ x≤k+m := by simp only [code]; split_ifs <;> simp <;> omega

private theorem law (m p q : Nat) (pq : p ≤ q) (end' : q ≤ 2 * m) :
    gap (code m p) (code m q)=min (q-p) (2*m-(q-p)) := by
  have nested (U V : Finset Nat) (sub : U⊆V) : gap U V=V.card-U.card := by
    rw [gap,sdiff_eq_empty_iff_subset.mpr sub,card_empty,zero_add,card_sdiff_of_subset sub]
  have size x (bound : x≤m) : (range m \ range x).card=m-x := by
    rw [card_sdiff_of_subset (pref m x bound),card_range,card_range]
  have sym (U V : Finset Nat) : gap U V=gap V U := Nat.add_comm ..
  by_cases right : q≤m
  · have lp : p≤m := by omega
    simp only [code,lp,right,ite_true]; rw [nested _ _ (pref _ _ pq),card_range,card_range]; omega
  by_cases left : p≤m
  · simp only [code,left,right,ite_true,ite_false]
    have meet : range p ∩ (range m \ range (q-m))=range p \ range (q-m) := by
      ext k; simp; omega
    have a:=parity (range p) (range m \ range (q-m)); rw [meet,size _ (by omega),card_range] at a
    by_cases eq : p≤q-m
    · rw [sdiff_eq_empty_iff_subset.mpr (pref _ _ eq),card_empty] at a; omega
    · rw [card_sdiff_of_subset (pref _ _ (by omega)),card_range,card_range] at a; omega
  · simp only [code,left,right,ite_false]; rw [sym,nested _ _ (by intro k; simp; omega),
      size _ (by omega),size _ (by omega)]; omega

/-- **A priced gap separates the consecutive candidate sites on either side of it.**
Represent a fixed book by the set of ticket names reporting an excess at each
candidate. Read the null signature at both ends of the row of real sites.
At each gap charge its specified natural fee once per ticket whose status
changes there, including the two outer gaps. Thus every nonempty ordinary
interval pays its two endpoint fees and repeated intervals pay separately.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
the ordered tape. The endpoint accounting is local. Defined here. -/
def price (N : Nat) (w : Nat → Nat) (S : Nat → Finset Nat) :=
  ∑ j ∈ range N, (w j * gap (S j) (S (j+1)))

/-- **Site-specific error budgets and unequal endpoint fees have a sharp joint price.**
There are N gaps, with N at least two, and N minus one ordered candidate peak
sites. The null model occupies both endpoints 0 and N and has the same error
allowance there. Each model has its own natural number of possible wrong
tickets. An ordinary interval gives a consecutive positive signature along
these sites. For known positive excess size require every two different
locations, including the null, to differ on more tickets than the sum of their
allowances. With nonnegative integer endpoint fees, take any cheapest gap h.
The least bill is the sum, over all gaps, of its fee times one plus the two
adjacent allowances, with one additional cheapest endpoint if N is odd.
One interval book attains all these charges simultaneously; the lower bound
applies without assuming consecutive supports of individual tickets.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies local tape addresses. The exact priced redundancy is local. Proved here. -/
theorem optimal (N : Nat) (two : 2 ≤ N) (e w : Nat → Nat) (end' : e N = e 0)
    (h : Nat) (hh : h < N) (least : ∀ j < N, w h ≤ w j) :
    let need := fun j => e j+e (j+1)+1
    let bill := (∑ j ∈ range N,w j*need j)+w h*(N%2)
    let safe := fun (S : Nat → Finset Nat) => ∀ i j, i<j → j≤N → (i≠0 ∨ j≠N) →
      e i+e j<gap (S i) (S j)
    (∃ S : Nat → Finset Nat, S 0=∅ ∧ S N=∅ ∧
      (∀ i j k, i≤j → j≤k → k≤N → ∀ z ∈ S i, z ∈ S k → z ∈ S j) ∧ safe S ∧ price N w S=bill) ∧
      ∀ S : Nat → Finset Nat, S 0=S N → safe S → bill≤price N w S := by
  classical
  intro need bill safe
  have base n : (∑ j ∈ range n,need j)+e 0=2*(∑ j ∈ range n,e j)+e n+n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,sum_range_succ]; dsimp only [need] at *; omega
  have lower (S : Nat → Finset Nat) (closed : S 0=S N) (s : safe S) : bill≤price N w S := by
    let d:=fun j => gap (S j) (S (j+1))
    have edge j (jm : j<N) : need j≤d j := s j (j+1) (by omega) (by omega) (by omega)
    have ev n : ∃ v,(∑ j ∈ range n,d j)+2*v+(S 0).card=2*(∑ j ∈ range n,(S j).card)+(S n).card := by
      induction n with
      | zero => exact ⟨0,by simp⟩
      | succ n ih =>
        obtain ⟨v,vh⟩:=ih; refine ⟨v+(S n ∩ S (n+1)).card,?_⟩
        have next:=parity (S n) (S (n+1)); change d n+_= _ at next
        rw [sum_range_succ,sum_range_succ]; omega
    have below : (∑ j ∈ range N,w j*need j)≤price N w S :=
      sum_le_sum (fun j jm => Nat.mul_le_mul_left (w j) (edge j (mem_range.mp jm)))
    by_cases even : N%2=0
    · simpa [bill,even] using below
    have extra : ∃ j<N,need j<d j := by
      by_contra! no; have eq:=sum_congr (s₁:=range N) rfl (fun j jm =>
        (no _ (mem_range.mp jm)).antisymm (edge j (mem_range.mp jm)))
      obtain ⟨v,vh⟩:=ev N; rw [eq,closed] at vh; have b:=base N; rw [end'] at b
      have nb : (range N).sum need = 2*(range N).sum e+N := by
        change (range N).sum need+e 0=2*(range N).sum e+e 0+N at b; omega
      rw [nb] at vh
      have rem:=congrArg (· % 2) (Nat.add_right_cancel vh)
      apply even; simpa [Nat.add_mod] using rem
    obtain ⟨j,jm,jg⟩:=extra
    have comp k (km : k<N) : w k*need k+(if k=j then w h else 0)≤w k*d k := by
      split_ifs with same
      · subst k; have z:=Nat.mul_le_mul_left (w j) (show need j+1≤d j by omega)
        rw [Nat.mul_add,Nat.mul_one] at z; have l:=least j jm; omega
      · simpa using Nat.mul_le_mul_left (w k) (edge k km)
    have b:=sum_le_sum (s:=range N) (fun k km => comp k (mem_range.mp km))
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr jm)] at b
    simpa [bill,price,d,show N%2=1 by omega] using b
  refine ⟨?_,lower⟩
  let width:=fun j => need j+(if j=h then N%2 else 0)
  let pos:=fun j => ∑ x ∈ range j,width x
  have stride j : pos (j+1)=pos j+width j := sum_range_succ ..
  have origin : pos 0=0 := by simp [pos]
  have mono : Monotone pos := monotone_nat_of_le_succ (fun j => by rw [stride]; omega)
  have wh j : e j+e (j+1)+1≤width j := Nat.le_add_right ..
  have stretch i j (lt : i<j) : pos i+e i+e j+1≤pos j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [stride]; have v:=wh j; rcases (show i≤j by omega).eq_or_lt with same|l
      · subst j; omega
      · have u:=ih l; omega
  have full : pos N=(∑ j ∈ range N,need j)+N%2 := by
    dsimp [pos,width]; rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hh)]
  let m:=pos N/2
  have size : pos N=2*m := by have b:=base N; rw [end'] at b; dsimp [m]; omega
  let S:=fun i => code m (pos i)
  have orig : S 0=∅ := by simp [S,code,origin]
  have last : S N=∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro k km
    have t:=(membership m (pos N) k).mp km; omega
  have dist i j (le : i≤j) (up : j≤N) :
        gap (S i) (S j)=min (pos j-pos i) (pos N-(pos j-pos i)) := by
    dsimp [S]; rw [law _ _ _ (mono le) (by rw [←size]; exact mono up),←size]
  have s : safe S := by
    intro i j lt up valid; rw [dist i j lt.le up]; have bound:=stretch i j lt
    have d:=mono up; have o:=origin
    rcases valid with start|finish
    · have v:=stretch 0 i (by omega); by_cases eq : j=N
      · subst j; rw [end']; omega
      · have t:=stretch j N (by omega); omega
    · have t:=stretch j N (by omega); by_cases eq : i=0
      · subst i; rw [end'] at t; omega
      · have v:=stretch 0 i (by omega); omega
  refine ⟨S,orig,last,?_,s,le_antisymm ?_ (lower S (orig.trans last.symm) s)⟩
  · intro i j k ij jk up z zi zk
    have mem t : z ∈ S t ↔ _ := membership m (pos t) z
    obtain ⟨a,b,_⟩:=(mem i).mp zi
    obtain ⟨_,_,c⟩:=(mem k).mp zk
    exact (mem j).mpr ⟨a,b.trans_le (mono ij),(mono jk).trans c⟩
  · have ub j (jm : j ∈ range N) : w j*gap (S j) (S (j+1))≤w j*width j := by
      rw [dist j (j+1) (by omega) (by have :=mem_range.mp jm; omega),stride]
      exact Nat.mul_le_mul_left _ (by omega)
    have l:=sum_le_sum ub; change price N w S≤_ at l
    have rhs : (∑ j ∈ range N,w j*width j)=bill := by
      simp only [width,Nat.mul_add,bill,sum_add_distrib]; congr 1
      have eq j : w j*(if j=h then N%2 else 0)=if j=h then w h*(N%2) else 0 := by
        split_ifs <;> simp_all
      simp_rw [eq]; rw [sum_ite_eq',ite_eq_left (mem_range.mpr hh)]
    exact l.trans_eq rhs

/-- **A positive peak of unknown height costs no extra tickets when the null allowance dominates.**
Use any finite book of ordinary interval tickets on the ordered eligible
sites. Site zero represents no extra toll and its signature is empty. At a
real site a strictly positive excess adds the same height to each covering
ticket, with zero change elsewhere. Each possible site has its own natural
corruption allowance, never exceeding the null allowance. All the signatures
for known unit height separate distinct sites by more than the sum of their
allowances exactly when the actual real-valued readings separate every two
different site-and-height models to the same standard, even two different
heights at one site. The null has only one physical state. The same equivalence
holds without any consecutivity restriction on the ticket names in this lemma.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
tape travel. The unmeasured-height separation result is local. Proved here. -/
theorem amplitudes (n : ℕ) (e : Fin (n + 1) → ℕ) (S : Fin (n + 1) → Finset ℕ)
    (null : S 0 = ∅)
    (dom : ∀ i, e i ≤ e 0) :
    let obs := fun (i : Fin (n+1)) (a : ℝ) (z : ℕ) => if z ∈ S i then a else 0
    let diff := fun (i j : Fin (n+1)) (a b : ℝ) =>
      ((S i∪S j).filter (fun z => obs i a z≠obs j b z)).card
    (∀ i j,i≠j → e i+e j<gap (S i) (S j)) ↔
      ∀ i j a b, 0<a → 0<b → (i≠j ∨ i≠0 ∧ a≠b) → e i+e j<diff i j a b := by
  classical
  intro obs diff
  have exactOne i j a (ap : 0<a) : diff i j a a=gap (S i) (S j) := by
    have eq : (S i∪S j).filter (fun z => obs i a z≠obs j a z)=(S i\S j)∪(S j\S i) := by
      ext z; by_cases m : z ∈ S i <;> by_cases k : z ∈ S j <;> simp [obs,m,k,ap.ne',ap.ne]
    dsimp only [diff]; rw [eq,card_union_of_disjoint (by
      apply disjoint_left.mpr; intro z m k; exact (mem_sdiff.mp m).2 (mem_sdiff.mp k).1)]; rfl
  have all i j a b (ap : 0<a) (bp : 0<b) (ne : a≠b) : diff i j a b=(S i∪S j).card := by
    dsimp only [diff]; congr 1; apply filter_true_of_mem; intro z zm
    rcases mem_union.mp zm with m|m
    · by_cases k : z ∈ S j <;> simp [obs,m,k,ap.ne',ne]
    · by_cases k : z ∈ S i <;> simp [obs,m,k,bp.ne,ne]
  constructor
  · intro safe i j a b ap bp models; by_cases same : a=b
    · subst b; rw [exactOne _ _ _ ap]; exact safe _ _ (models.resolve_right (by simp))
    rw [all i j a b ap bp same]; by_cases ij : i=j
    · subst j; have other:=models.resolve_left (by simp); have h:=safe i 0 other.1
      simp only [null,gap,sdiff_empty,empty_sdiff,card_empty,add_zero] at h
      rw [union_idempotent]; have d:=dom i; omega
    · have h:=safe i j ij
      have z:=card_le_card (show (S i\S j)∪(S j\S i)⊆S i∪S j by
        intro z m; rcases mem_union.mp m with h|h
        · exact mem_union_left _ (mem_sdiff.mp h).1
        · exact mem_union_right _ (mem_sdiff.mp h).1)
      rw [card_union_of_disjoint (by
        apply disjoint_left.mpr; intro z m k; exact (mem_sdiff.mp m).2 (mem_sdiff.mp k).1)] at z
      exact h.trans_le z
  · intro real i j ne; have h:=real i j 1 1 zero_lt_one zero_lt_one (Or.inl ne)
    rwa [exactOne i j 1 zero_lt_one] at h

end PeakAudit
