/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # One write order against priced suppression of shared tape operations -/

@[expose] public section
namespace WriteBarrier
open Finset

/-- **A block of operations shields a cell by the total suppression price of its covering writes.**
Each operation in the finite set either covers the named cell or leaves it
alone. The bill sums the natural prices of all covering operations in the
set. Prices may be zero, and the same operation can cover several cells.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape cells. The suppression bill is local. Defined here. -/
def coverBill {I C : Type*} (price : I → ℕ) (touch : I → C → Bool) (s : Finset I) (c : C) :=
  ∑ i ∈ s,if touch i c then price i else 0

private theorem monoBill {I C : Type*} (w : I → ℕ) (hit : I → C → Bool) {s t : Finset I}
    (sub : s ⊆ t) (c : C) : coverBill w hit s c ≤ coverBill w hit t c := by
  classical
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

/-- **Robustness means every affordable deletion leaves only allowed final symbols.**
The finite operation roster has timestamps $t$. At each named observation a
Boolean table specifies coverage; $ok$ allows or forbids the covering write's
payload, and $initial$ specifies whether the untouched cell would pass.
Deleting a subset costs the sum of its operation prices. For every deletion
costing strictly less than $B$, an untouched cell must pass and every latest
surviving writer to a touched cell must be allowed. In a schedule, timestamps
are distinct. One deletion removes an operation on all cells simultaneously.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape reads and writes. The robust final-state test is local. Defined here. -/
def safe {I C : Type*} (U : Finset I) (w : I → ℕ) (hit : I → C → Bool) (ok : I → C → Prop)
    (initial : C → Prop) (B : ℕ) (t : I → ℕ) := ∀ c (D : Finset I),D ⊆ U → (∑ i ∈ D,w i)<B →
    ((∀ i ∈ U,hit i c=true → i ∈ D) → initial c) ∧
    ∀ i ∈ U,hit i c=true → i ∉ D → (∀ j ∈ U,t i<t j → hit j c=true → j ∈ D) → ok i c

private theorem allCost {I C : Type*} (U : Finset I) (w : I → ℕ)
    (hit : I → C → Bool) (c : C) : coverBill w hit U c=∑ i ∈ U.filter (fun k => hit k c),w i := by
  simp [coverBill,sum_ite]

/-- **The affordable-deletion test is equivalent to one protection bill for every bad writer.**
For a finite roster, fixed timestamps, nonnegative integer prices and a
natural threshold $B$, robustness requires the full covering bill at every
cell whose initial value is forbidden to be at least $B$. For each covering
writer whose symbol is forbidden, just the strictly later covering writers
must likewise cost at least $B$. These conditions suffice simultaneously
for all the cells, even when their sets of covering operations overlap.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered tape updates. The protection test is local. Proved here. -/
theorem protect {I C : Type*} (U : Finset I) (w : I → ℕ) (hit : I → C → Bool)
    (ok : I → C → Prop) (initial : C → Prop) (B : ℕ) (t : I → ℕ) :
    safe U w hit ok initial B t ↔ (∀ c,¬initial c → B ≤ coverBill w hit U c) ∧
      ∀ i ∈ U,∀ c,hit i c=true → ¬ok i c → B ≤ coverBill w hit (U.filter (fun j => t i<t j)) c := by
  classical
  constructor
  · intro h; constructor
    · intro c no; by_contra! low; rw [allCost] at low
      exact no ((h c _ (filter_subset ..) low).1 (fun i im m => mem_filter.mpr ⟨im,m⟩))
    · intro i im c ic no; by_contra! low; rw [allCost] at low
      have yes:=(h c _ ((filter_subset ..).trans (filter_subset ..)) low).2 i im ic (by simp)
      exact no (yes (fun j jm later m => mem_filter.mpr ⟨mem_filter.mpr ⟨jm,later⟩,m⟩))
  · rintro ⟨cold,hot⟩ c D du cheap; constructor
    · intro gone; by_contra no; have b:=cold c no; rw [allCost] at b
      have sub : U.filter (fun k => hit k c) ⊆ D :=
        fun i m => gone i (mem_filter.mp m).1 (mem_filter.mp m).2
      have le:=sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun _ _ _ => Nat.zero_le _); omega
    · intro i im ic _ gone; by_contra no; have b:=hot i im c ic no; rw [allCost] at b
      have sub : (U.filter (fun j => t i<t j)).filter (fun j => hit j c) ⊆ D := by
        intro j m; obtain ⟨v,k⟩:=mem_filter.mp m; obtain ⟨jm,jt⟩:=mem_filter.mp v
        exact gone j jm jt k
      have le:=sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun _ _ _ => Nat.zero_le _); omega

private theorem peel {I : Type*} (U : Finset I) (R : Finset I → I → Prop)
    (anti : ∀ a b : Finset I,a ⊆ b → ∀ x,R b x → R a x) :
    (∀ S ⊆ U,S.Nonempty → ∃ i ∈ S,R S i) ↔
      ∃ t : I → ℕ,Set.InjOn t U ∧ ∀ i ∈ U,R (U.filter (fun j => t j ≤ t i)) i := by
  classical
  constructor
  · intro h
    have build (S : Finset I) (sub : S ⊆ U) : ∃ t : I → ℕ,Set.InjOn t S ∧
        (∀ i ∈ S,t i<S.card) ∧ ∀ i ∈ S,R (S.filter (fun j => t j ≤ t i)) i := by
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        by_cases e : S.Nonempty
        · obtain ⟨x,xm,ready⟩:=h S sub e
          obtain ⟨t,inj,lt,ok⟩:=ih (S.erase x) (erase_ssubset xm) ((erase_subset ..).trans sub)
          let f:=fun i => if i=x then (S.erase x).card else t i
          have pre i (im : i ∈ S) (ne : i≠x) := lt i (mem_erase.mpr ⟨ne,im⟩)
          have card:=card_erase_of_mem xm; have pos:=card_pos.mpr e
          refine ⟨f,?_,?_,?_⟩
          · intro i im j jm eq; change f i=f j at eq
            by_cases ix : i=x
            · by_cases jx : j=x
              · exact ix.trans jx.symm
              · exact ((Nat.ne_of_lt (pre j jm jx)) (by simpa [f,ix,jx] using eq.symm)).elim
            · by_cases jx : j=x
              · exact ((Nat.ne_of_lt (pre i im ix)) (by simpa [f,ix,jx] using eq)).elim
              · exact inj (mem_erase.mpr ⟨ix,im⟩) (mem_erase.mpr ⟨jx,jm⟩)
                  (by simpa [f,ix,jx] using eq)
          · intro i im; by_cases ix : i=x
            · simp only [f,ite_eq_left ix]; omega
            · simp only [f,ite_eq_right ix]; have:=pre i im ix; omega
          · intro i im; by_cases ix : i=x
            · subst i; exact anti _ S (filter_subset ..) x ready
            · apply anti _ _ _ i (ok i (mem_erase.mpr ⟨ix,im⟩)); intro j m
              obtain ⟨jm,le⟩:=mem_filter.mp m; have ij:=pre i im ix
              by_cases jx : j=x
              · simp [f,jx,ix] at le; omega
              · exact mem_filter.mpr ⟨mem_erase.mpr ⟨jx,jm⟩,by simpa [f,jx,ix] using le⟩
        · rw [not_nonempty_iff_eq_empty] at e; subst S; exact ⟨fun _ => 0,by simp,by simp,by simp⟩
    obtain ⟨t,inj,_,v⟩:=build U Subset.rfl; exact ⟨t,inj,v⟩
  · rintro ⟨t,_,ok⟩ S sub ne; obtain ⟨i,im,hi⟩:=exists_max_image S t ne
    exact ⟨i,im,anti S _ (fun j jm => mem_filter.mpr ⟨sub jm,hi j jm⟩) _ (ok i (sub im))⟩

/-- **A remaining-set barrier is the exact obstruction to a deletion-resistant write order.**
Give a finite roster, nonnegative integer operation prices, the allowed
final payloads of all cells, their allowed initial values and any required
precedence relation. A robust schedule with distinct timestamps exists at
budget $B$ exactly when both conditions hold. Each forbidden initial cell
has total covering price at least $B$. In every nonempty remaining subset
there is a writer with no required successor still in that subset and, for
every cell on which that writer leaves a forbidden payload, at least $B$
of covering price *outside* the subset. The same schedule protects every
cell against every common deletion costing strictly less than $B$. Cyclic
precedence, ties in prices and zero cost are allowed in the test.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed writes. The simultaneous barrier criterion is local. Proved here. -/
theorem barriers {I C : Type*} [DecidableEq I] (U : Finset I) (w : I → ℕ) (hit : I → C → Bool)
    (ok : I → C → Prop) (initial : C → Prop) (P : I → I → Prop) (B : ℕ) :
    (∃ t : I → ℕ,Set.InjOn t U ∧ (∀ i ∈ U,∀ j ∈ U,P i j → t i<t j) ∧ safe U w hit ok initial B t) ↔
    (∀ c,¬initial c → B ≤ coverBill w hit U c) ∧ ∀ S ⊆ U,S.Nonempty → ∃ i ∈ S,
      (∀ j ∈ S,¬P i j) ∧ ∀ c,hit i c=true → ¬ok i c → B ≤ coverBill w hit (U\S) c := by
  classical
  let R:=fun (S : Finset I) i => (∀ j ∈ S,¬P i j) ∧
    ∀ c,hit i c=true → ¬ok i c → B ≤ coverBill w hit (U\S) c
  have anti (s t : Finset I) (st : s ⊆ t) i (h : R t i) : R s i :=
    ⟨fun j m => h.1 j (st m),fun c m n =>
      (h.2 c m n).trans (monoBill w hit (sdiff_subset_sdiff Subset.rfl st) c)⟩
  have split (t : I → ℕ) i : U\U.filter (fun j => t j ≤ t i)=U.filter (fun j => t i<t j) := by
    ext j; by_cases m : j ∈ U <;> simp [m,not_le]
  constructor
  · rintro ⟨t,inj,order,safe'⟩; obtain ⟨cold,hot⟩:=(protect ..).mp safe'
    refine ⟨cold,(peel U R anti).mpr ⟨t,inj,?_⟩⟩; intro i im; constructor
    · intro j jm p; obtain ⟨ju,low⟩:=mem_filter.mp jm; exact low.not_gt (order i im j ju p)
    · intro c m no; rw [split]; exact hot i im c m no
  · rintro ⟨cold,ready⟩; obtain ⟨t,inj,h⟩:=(peel U R anti).mp ready
    refine ⟨t,inj,?_,(protect ..).mpr ⟨cold,?_⟩⟩
    · intro i im j jm p; by_contra! low; exact (h i im).1 j (mem_filter.mpr ⟨jm,low⟩) p
    · intro i im c m n; rw [←split]; exact (h i im).2 c m n

end WriteBarrier
