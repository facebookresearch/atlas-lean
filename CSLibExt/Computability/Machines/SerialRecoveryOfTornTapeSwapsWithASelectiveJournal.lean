/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Serializable recovery of half-written disjoint swaps -/

@[expose] public section
namespace TornSwaps

/-- **A serial repair restores one missing name in each pair of duplicate addresses.**
The crash has two copies of each of finitely many donors, at its false and true address.
A matching permutation assigns the missing names to donors. Either copy address may be
replaced by the missing partner, representing completion or undo of that particular swap;
untouched tape addresses do not enter the experiment.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed cells. The two-address repair rule is local. Defined here. -/
def repair {A : Type*} {n : ℕ} (d l : Fin n → A) (f : Equiv.Perm (Fin n))
    (side : Fin n → Bool) (i : Fin n) (b : Bool) := if b = side i then l (f i) else d i

/-- **A repaired tape determines its hidden pairing of donors and missing names.**
The finite roster of missing names has no repetitions, and no donor is a missing name.
Two matching permutations can produce a common serial repair, with arbitrary choices of
which copy survives in each pair, exactly when the matchings coincide. With the matching
known, putting all missing partners on the same side is always one valid serial recovery.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies cell values. The serial repair separation is local. Proved here. -/
theorem separate {A : Type*} {n : ℕ} (d : Fin n → A) (l : Fin n ↪ A)
    (apart : ∀ i j, d i ≠ l j) (f g : Equiv.Perm (Fin n)) :
    (∃ a b, repair d l f a = repair d l g b) ↔ f = g := by
  constructor
  · rintro ⟨a,b,eq⟩; apply Equiv.ext; intro i; apply l.injective
    have h := congrFun (congrFun eq i) (a i); simp only [repair,ite_true] at h
    split at h
    · exact h
    · exact False.elim (apart i (f i) h.symm)
  · rintro rfl; exact ⟨fun _ => false,fun _ => false,rfl⟩

/-- **A selective journal records the exact identities of the monitored swaps in flight.**
For each donor and missing name index on a finite crash roster, mark its pair precisely
when that edge type is logged and the matching assigns that missing name to that donor.
No choice of surviving address or information about unmonitored edges is reported.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies writes. The selective journal experiment is local. Defined here. -/
def entry {A : Type*} {n : ℕ} (log : A → A → Prop) (d l : Fin n → A)
    (f : Equiv.Perm (Fin n)) (i j : Fin n) := log (d i) (l j) ∧ f i = j

/-- **An alternating circuit passes to the next missing name cyclically.**
A finite roster index determines a successor index on that same roster, wrapping to zero
after its last element. An index itself witnesses that its roster is nonempty.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies cell indices. The cyclic index convention is local. Defined here. -/
def next {m : ℕ} (i : Fin m) : Fin m := ⟨(i.val+1)%m,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
private def around {m : ℕ} (pos : 1 < m) : Equiv.Perm (Fin m) := by
  let _ : NeZero m := ⟨by omega⟩
  exact Equiv.addRight 1
private theorem advance {m : ℕ} (pos : 1 < m) (i : Fin m) : around pos i = next i := by
  let _ : NeZero m := ⟨by omega⟩
  apply Fin.ext; change (i.val+(1%m))%m=(i.val+1)%m
  rw [Nat.mod_eq_of_lt pos]
private theorem changed {m : ℕ} (pos : 1 < m) (i : Fin m) : next i ≠ i := by
  intro eq; have h := congrArg Fin.val eq; change (i.val+1)%m=i.val at h
  by_cases lt : i.val+1<m
  · rw [Nat.mod_eq_of_lt lt] at h; omega
  · rw [show i.val+1=m by omega,Nat.mod_self] at h; omega

/-- **An unlogged alternating circuit gives two placements for the same missing records.**
Fix a concurrency limit and allowed and logged ordered pairs of donor and missing name.
A circuit has at least two donors and at most the limit. The donors are distinct, the
missing names are distinct, and the two lists are disjoint. Each donor can be paired to
its own missing name or the next one cyclically, and none of those edges is monitored.
For symmetric allowed and monitored swap types this is an even simple cycle on names.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named tape records. The alternating crash circuit is local. Defined here. -/
def circuit {A : Type*} (R log : A → A → Prop) (K : ℕ) := ∃ m, 1 < m ∧ m ≤ K ∧
  ∃ d l : Fin m ↪ A, (∀ i j, d i ≠ l j) ∧ ∀ i,
    R (d i) (l i) ∧ ¬log (d i) (l i) ∧ R (d i) (l (next i)) ∧ ¬log (d i) (l (next i))

private theorem extract {A : Type*} (R log : A → A → Prop) {n : ℕ} (d l : Fin n ↪ A)
    (apart : ∀ i j, d i ≠ l j) (f g : Equiv.Perm (Fin n)) (different : f ≠ g)
    (one : ∀ i, R (d i) (l (f i))) (two : ∀ i, R (d i) (l (g i)))
    (same : ∀ i j, entry log d l f i j ↔ entry log d l g i j) : circuit R log n := by
  classical
  obtain ⟨a,ne⟩ : ∃ a, f a ≠ g a := by simpa [Equiv.ext_iff] using different
  let p := g.trans f.symm
  have moved : p a ≠ a := by
    intro e; have v := congrArg f e; change f (f.symm (g a)) = f a at v
    rw [f.apply_symm_apply] at v; exact ne v.symm
  let m := Function.minimalPeriod (⇑p) a
  have h : Function.IsPeriodicPt (⇑p) (orderOf p) a := by
    change (⇑p)^[(orderOf p)] a=a; rw [←Equiv.Perm.coe_pow,pow_orderOf_eq_one]; rfl
  have pos : 0 < m := h.minimalPeriod_pos (orderOf_pos p)
  have wide : 1 < m := by
    by_contra! lo; have u := Function.isPeriodicPt_minimalPeriod (⇑p) a
    change (⇑p)^[m] a=a at u; rw [show m=1 by omega] at u; exact moved u
  let u : Fin m ↪ Fin n := ⟨fun i => (⇑p)^[i.val] a,fun i j h => Fin.ext
    (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)⟩
  have size : m ≤ n := by simpa using Fintype.card_le_of_injective u u.injective
  have shift (i : Fin m) : u (next i)=p (u i) := by
    change (⇑p)^[(i.val+1)%m] a = p ((⇑p)^[i.val] a)
    rw [Function.iterate_mod_minimalPeriod_eq,Function.iterate_succ_apply']
  let left := u.trans d; let right := (u.trans f.toEmbedding).trans l
  refine ⟨m,wide,size,left,right,fun i j => apart (u i) (f (u j)),?_⟩; intro i
  have diff : f (u i) ≠ g (u i) := by
    intro e; apply changed wide i; apply u.injective; rw [shift]; change f.symm (g (u i)) = u i
    rw [←e,f.symm_apply_apply]
  have edge : f (u (next i)) = g (u i) := by rw [shift]; exact f.apply_symm_apply _
  change R (d (u i)) (l (f (u i))) ∧ ¬log (d (u i)) (l (f (u i))) ∧
    R (d (u i)) (l (f (u (next i)))) ∧ ¬log (d (u i)) (l (f (u (next i))))
  rw [edge]; refine ⟨one _,?_,two _,?_⟩
  · intro on; exact diff ((same _ _).mp ⟨on,rfl⟩).2.symm
  · intro on; exact diff ((same _ _).mpr ⟨on,rfl⟩).2

/-- **A journal suffices for serial crash recovery exactly when no short unlogged circuit exists.**
Fix a concurrency bound and the allowed and monitored swap types. For any bank within the
bound, every duplicated donor and missing name is distinct within its list, and the lists
are disjoint. A decoder of the crash contents and journal can produce one physical repair
valid for every compatible matching exactly when no unlogged alternating circuit fits the
bound. In the bad case two actual matchings on the very same duplicate addresses have the
same journal but disjoint serial repairs. Other, untouched cells may retain arbitrary names
outside the two rosters.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape updates. The full partial-journal recovery test is local. Proved here. -/
theorem recover {A : Type*} (R log : A → A → Prop) (K : ℕ) : ¬circuit R log K ↔
    ∀ n ≤ K, ∀ (d l : Fin n ↪ A), (∀ i j, d i ≠ l j) →
      ∃ decode : (Fin n → Fin n → Prop) → Fin n → Bool → A,
        ∀ f : Equiv.Perm (Fin n), (∀ i, R (d i) (l (f i))) →
        ∃ b, decode (entry log d l f) = repair d l f b := by
  classical
  constructor
  · intro good n nK d l apart
    let fit := fun (h : Fin n → Fin n → Prop) (f : Equiv.Perm (Fin n)) =>
      (∀ i, R (d i) (l (f i))) ∧ entry log d l f = h
    let select := fun h => if v : ∃ f, fit h f then v.choose else 1
    refine ⟨fun h => repair d l (select h) (fun _ => false),?_⟩; intro f ok
    let a := entry log d l f; have existsF : ∃ g, fit a g := ⟨f,ok,rfl⟩
    have sel : fit a (select a) := by
      simpa only [select,dite_eq_left existsF] using existsF.choose_spec
    have eq : select a=f := by
      by_contra ne; obtain ⟨m,wide,size,rest⟩ := extract R log d l apart _ _ ne sel.1 ok
        (fun i j => Iff.of_eq (congrFun (congrFun sel.2 i) j))
      exact good ⟨m,wide,size.trans nK,rest⟩
    refine ⟨fun _ => false,?_⟩; change repair d l (select a) _ = _; rw [eq]
  · rintro rule ⟨m,wide,cap,d,l,apart,edges⟩; obtain ⟨dec,win⟩ := rule _ cap d l apart
    let f := Equiv.refl (Fin m); let g := around wide
    have same : entry log d l f = entry log d l g := by
      funext i j; apply propext; constructor
      · rintro ⟨on,rfl⟩; exact False.elim ((edges i).2.1 on)
      · rintro ⟨on,rfl⟩; change log (d i) (l (around wide i)) at on
        rw [advance] at on; exact False.elim ((edges i).2.2.2 on)
    obtain ⟨a,ha⟩ := win f (fun i => (edges i).1)
    obtain ⟨b,hb⟩ := win g (fun i => by
      change R _ (l (around wide i)); rw [advance]; exact (edges i).2.2.1)
    rw [same] at ha; have eq := (separate d l apart f g).mp ⟨a,b,ha.symm.trans hb⟩
    let i : Fin m := ⟨0,by omega⟩; apply changed wide i; rw [←advance wide]
    exact (Equiv.ext_iff.mp eq i).symm

end TornSwaps
