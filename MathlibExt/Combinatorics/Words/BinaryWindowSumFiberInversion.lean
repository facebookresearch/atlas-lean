/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Recovering binary words from consecutive window populations -/

@[expose] public section
namespace WindowBits
open Finset

/-- **The report at a start is the sum of the next fixed number of bit values.**
Positions outside the observed segment will be fixed to zero in the inverse problem.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and indices, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
contiguous factors. The window report is local. Defined here. -/
def report (k : Nat) (v : Nat → Int) (i : Nat) := ∑ j ∈ range k,v (i+j)

/-- **Adjacent reports propagate the unknown initial bit down each residue class.**
The offset is the accumulated difference along the chain starting at that residue.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and indices, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed positions. The propagation rule is local. Defined here. -/
def shift (k : Nat) (C : Nat → Int) (i : Nat) :=
  ∑ j ∈ range (i/k),(C (i%k+j*k+1)-C (i%k+j*k))

open scoped Classical in
/-- **Forced and free residue bits determine the feasibility and exact window-report multiplicity.**
For a positive window length $k$, allow only initial bits that stay binary throughout their
residue chain. If any class
has no allowed bit, there is no word. Otherwise mandatory ones must fit the initial
window sum; its remaining ones are chosen among precisely the classes allowing both
bits. Padding beyond the segment is fixed, so every initial choice names one word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and indices, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite factors. The inverse and its binomial count are local. Proved here. -/
theorem fibers (k m : Nat) (hk : 0 < k) (C : Nat → Int) :
    let n := k+m; let bit := fun z : Int => z=0 ∨ z=1
    let W := {v : Nat → Int // (∀ i < n,bit (v i)) ∧ (∀ i,n ≤ i → v i=0) ∧ ∀ i ≤ m,report k v i=C i}
    let allow := fun r (b : Int) => ∀ j < n,j%k=r → bit (b+shift k C j)
    let forced := (range k).filter (fun r => ¬allow r 0)
    let free := (range k).filter (fun r => allow r 0 ∧ allow r 1)
    let d := (C 0).toNat-forced.card
    let ok := (∀ r < k,allow r 0 ∨ allow r 1) ∧ C 0=(forced.card : Int)+d ∧ d ≤ free.card
    (Nonempty W ↔ ok) ∧ Nat.card W=(if ok then free.card.choose d else 0) := by
  classical
  intro n bit W allow forced free d ok
  let build (S : Finset Nat) (i : Nat) : Int :=
    if i < n then (if i%k ∈ S then 1 else 0)+shift k C i else 0
  have first {i} (h : i < k) : shift k C i=0 := by simp [shift,Nat.div_eq_of_lt h]
  have advance i : shift k C (i+k)=shift k C i+C (i+1)-C i := by
    simp only [shift,Nat.add_mod_right,Nat.add_div_right _ hk,sum_range_succ];
    rw [Nat.mul_comm (i/k),Nat.mod_add_div]; omega
  have diff (v i) : report k v (i+1)-report k v i=v (i+k)-v i := by
    have r := sum_range_succ (fun j => v (i+j)) k; have l := sum_range_succ' (fun j => v (i+j)) k
    simp only [Nat.add_zero,←Nat.add_assoc,Nat.add_right_comm i _ 1] at l; dsimp [report]; omega
  let init := fun (v : Nat → Int) => (range k).filter (fun i => v i=1)
  have inverse (v : W) : build (init v.val)=v.val := by
    funext i; by_cases inside : i < n
    · simp only [build,ite_eq_left inside]
      induction i using Nat.strong_induction_on with | ind i ih =>
        by_cases small : i < k
        · have b := v.property.1 i inside
          rcases b with z|o <;>
            simp_all only [init,first small,Nat.mod_eq_of_lt small,mem_filter,mem_range,
            true_and,ite_true,ite_false,add_zero,Int.zero_ne_one]
        · let j := i-k; have step : j+k=i := by dsimp [j]; omega
          have ji : j < i := by dsimp [j]; omega
          have jm : j < m := by dsimp only [n] at inside; omega
          have a := diff v.val j
          rw [v.property.2.2 _ (by omega),v.property.2.2 _ (by omega),step] at a
          have h := ih j ji (by omega); rw [←step,Nat.add_mod_right,advance,step]; omega
    · simp [build,inside,v.property.2.1 i (by omega)]
  have read (S : Finset Nat) (sub : S ⊆ range k) (v : Nat → Int) (e : build S=v) :
      init v=S ∧ report k v 0=(S.card : Int) := by
    subst v; have at' {i} (h : i < k) : build S i=if i ∈ S then 1 else 0 := by
      have lo : i < n := by dsimp [n]; omega
      simp [build,lo,first h,Nat.mod_eq_of_lt h]
    constructor
    · ext i; by_cases m : i ∈ S
      · have h := mem_range.mp (sub m); simp [init,h,at' h,m]
      · by_cases h : i < k <;> simp [init,h,m,at']
    · dsimp [report]; simp only [Nat.zero_add]
      rw [sum_congr rfl (fun i im => at' (mem_range.mp im)),sum_boole]
      have eq : (range k).filter (fun i => i ∈ S)=S := by
        ext i; simp only [mem_filter,and_iff_right_iff_imp]; exact fun m => sub m
      rw [eq]
  let feasible (S : Finset Nat) := S ⊆ range k ∧
    (∀ r < k,if r ∈ S then allow r 1 else allow r 0) ∧ (S.card : Int)=C 0
  have spec (S : Finset Nat) (h : feasible S) : ∃ v : W,init v.val=S := by
    have binary i (lt : i < n) : bit (build S i) := by
      have q := h.2.1 (i%k) (Nat.mod_lt _ hk); dsimp [build]; rw [ite_eq_left lt]
      split_ifs at * <;> exact q _ lt rfl
    have head := (read S h.1 _ rfl).2.trans h.2.2
    have windows i (le : i ≤ m) : report k (build S) i=C i := by
      induction i with
      | zero => exact head
      | succ i ih =>
        have di := diff (build S) i
        have small : i+k < n := by dsimp [n]; omega
        have changeBit : build S (i+k)-build S i=C (i+1)-C i := by
          simp only [build,ite_eq_left small,ite_eq_left (by omega : i < n),
            advance,Nat.add_mod_right]
          ring
        have e := di.trans changeBit; have start := ih (by omega); omega
    exact ⟨⟨build S,binary,fun i le => by simp [build,le.not_gt],windows⟩,(read S h.1 _ rfl).1⟩
  have valid (v : W) : feasible (init v.val) := by
    have sub : init v.val ⊆ range k := filter_subset ..; have e := inverse v
    refine ⟨sub,?_,(read _ sub _ e).2.symm.trans (v.property.2.2 0 (by omega))⟩
    intro r small; split_ifs <;> intro j lt eq <;> have bound := v.property.1 j lt <;>
      rw [←e] at bound <;> simpa [build,lt,eq, *] using bound
  let choices := free.powersetCard d
  have shell (S : Finset Nat) : feasible S ↔ ok ∧ ∃ T ∈ choices,S=forced ∪ T := by
    constructor
    · rintro ⟨sub,permit,size⟩
      have inc : forced ⊆ S := by
        intro i m; have h := permit i (mem_range.mp (mem_filter.mp m).1)
        by_contra no; rw [ite_eq_right no] at h; exact (mem_filter.mp m).2 h
      have extra : S \ forced ⊆ free := by
        intro i m; obtain ⟨im,no⟩ := mem_sdiff.mp m; have bound := sub im
        have one := permit i (mem_range.mp bound); rw [ite_eq_left im] at one
        exact mem_filter.mpr ⟨bound,by by_contra bad; exact no (mem_filter.mpr ⟨bound,bad⟩),one⟩
      have sz : (S \ forced).card=d := by rw [card_sdiff_of_subset inc]; dsimp [d]; rw [←size]; simp
      refine ⟨⟨?_,?_,by rw [←sz]; exact card_le_card extra⟩,
        S \ forced,mem_powersetCard.mpr ⟨extra,sz⟩,?_⟩
      · intro i b; have h := permit i b; split_ifs at h <;> tauto
      · dsimp [d]; have := card_le_card inc; rw [←size]; simp; omega
      · ext i; simp; grind
    · rintro ⟨⟨enough,target,_⟩,T,tm,rfl⟩; obtain ⟨sub,sz⟩ := mem_powersetCard.mp tm
      have dis : Disjoint forced T :=
        disjoint_left.mpr (fun i im m => (mem_filter.mp im).2 (mem_filter.mp (sub m)).2.1)
      refine ⟨union_subset (filter_subset ..) (sub.trans (filter_subset ..)),?_,?_⟩
      · intro i b; by_cases fm : i ∈ forced
        · simp only [mem_union,fm,true_or,ite_true]
          exact (enough _ b).resolve_left (mem_filter.mp fm).2
        · have zero : allow i 0 := by by_contra no; exact fm (mem_filter.mpr ⟨mem_range.mpr b,no⟩)
          by_cases t : i ∈ T <;>
            simp [fm,t,zero,(fun m => (mem_filter.mp (sub m)).2.2 : i ∈ T → allow i 1)]
      · rw [card_union_of_disjoint dis,sz]; push_cast; exact target.symm
  have eraseFree {T : Finset Nat} (m : T ∈ choices) : (forced ∪ T) \ forced=T := by
    have sub := (mem_powersetCard.mp m).1; ext i; simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨h,no⟩; exact h.resolve_left no
    · intro im; exact ⟨Or.inr im,fun f => (mem_filter.mp f).2 (mem_filter.mp (sub im)).2.1⟩
  have get {v : W} : ok := ((shell _).1 (valid v)).1
  have exists' (h : ok) : choices.Nonempty := by
    rw [show choices=free.powersetCard d from rfl]; exact powersetCard_nonempty.mpr h.2.2
  refine ⟨⟨fun ⟨v⟩ => @get v,?_⟩,?_⟩
  · intro h; obtain ⟨T,m⟩ := exists' h; obtain ⟨v,_⟩ := spec _ ((shell _).2 ⟨h,T,m,rfl⟩); exact ⟨v⟩
  · split_ifs with h
    · have chooseSet (v : W) : init v.val \ forced ∈ choices := by
        obtain ⟨_,T,tm,e⟩ := (shell _).1 (valid v); rwa [e,eraseFree tm]
      let enc (v : W) : choices := ⟨_,chooseSet v⟩
      have inj : Function.Injective enc := by
        intro v w eq; have z := congrArg Subtype.val eq
        change init v.val \ forced=init w.val \ forced at z
        obtain ⟨_,T,tm,l⟩ := (shell _).1 (valid v); obtain ⟨_,U,um,r⟩ := (shell _).1 (valid w)
        have same : init v.val=init w.val := by
          rw [l,r,eraseFree tm,eraseFree um] at z; rw [l,r,z]
        exact Subtype.ext ((inverse v).symm.trans ((congrArg build same).trans (inverse w)))
      have onto : Function.Surjective enc := by
        rintro ⟨T,m⟩; obtain ⟨v,e⟩ := spec _ ((shell _).2 ⟨h,T,m,rfl⟩); refine ⟨v,Subtype.ext ?_⟩
        change init v.val \ forced=T; rw [e,eraseFree m]
      rw [Nat.card_congr (Equiv.ofBijective enc ⟨inj,onto⟩),Nat.card_eq_fintype_card,
        Fintype.card_coe,card_powersetCard]
    · have : IsEmpty W := ⟨fun v => h (@get v)⟩; simp

end WindowBits
