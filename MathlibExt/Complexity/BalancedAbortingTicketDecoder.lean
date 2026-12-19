/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! # Uniform labelled outputs with an abort option -/

@[expose] public section
namespace TicketAbort
open Finset

/-- **A finite decoder table lists the tickets accepted for every output label.**
The ticket cells must be pairwise disjoint. Tickets in no listed cell are aborted. Exact
uniformity at positive acceptance means the listed cells have equal cardinality; the
all-abort table is allowed as an equal-count allocation with no conditional output law.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, biased-coin simulation, Lemmas 7.14–7.15, pp. 124–125,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source discusses the simulation of
random coins. Defined here. -/
def EqualTable {K I : Type*} (pool : Finset K) (t : I → Finset K) (c : Nat) :=
  (∀ i, t i ⊆ pool ∧ (t i).card=c) ∧ ∀ i j, i≠j → Disjoint (t i) (t j)

/-- **The least number of discards is the pool size modulo the positive number of labels.**
With $N$ equiprobable tickets and $q>0$ labels the feasible equal fiber sizes are exactly
zero through $\lfloor N/q\rfloor$. A maximizing table has $q\lfloor N/q\rfloor$ accepted
tickets. When the original output labels cannot be changed, the largest possible equal
fiber size is instead the size of the smallest original fiber. This includes an absent
label and permits all-abort as a degenerate allocation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, biased-coin simulation, Lemmas 7.14–7.15, pp. 124–125,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source discusses the simulation of
random coins. Proved here. -/
theorem optimum {K I : Type*} [Fintype I] [Nonempty I] (pool : Finset K)
    (existing : I → Finset K) (sub : ∀ i, existing i ⊆ pool)
    (dis : ∀ i j, i ≠ j → Disjoint (existing i) (existing j)) :
    let q := Fintype.card I
    (∀ c, (∃ t : I → Finset K, EqualTable pool t c) ↔ q*c≤pool.card) ∧
    (pool.card-q*(pool.card/q)=pool.card%q) ∧
    ∀ c, (∃ t : I → Finset K, EqualTable pool t c ∧ ∀ i,t i ⊆ existing i) ↔
      c≤univ.inf' univ_nonempty (fun i => (existing i).card) := by
  classical
  intro q
  have pack (ns : List I) (dn : ns.Nodup) (p : Finset K) (c : Nat) (room : ns.length*c≤p.card) :
      ∃ t : I → Finset K, (∀ i ∈ ns,t i ⊆ p ∧ (t i).card=c) ∧
        ∀ i ∈ ns,∀ j ∈ ns,i≠j → Disjoint (t i) (t j) := by
    induction ns generalizing p with
    | nil => exact ⟨fun _ => ∅,by simp,by simp⟩
    | cons a ns ih =>
      have enough : c≤p.card := by simp [Nat.add_mul] at room; omega
      obtain ⟨v,vp,sz⟩ := exists_subset_card_eq enough
      have rem : ns.length*c≤(p\v).card := by
        rw [card_sdiff_of_subset vp,sz]; simp [Nat.add_mul] at room; omega
      obtain ⟨t,ok,pair⟩ := ih (List.nodup_cons.mp dn).2 (p\v) rem
      refine ⟨Function.update t a v,?_,?_⟩
      · intro i hi; rcases List.mem_cons.mp hi with rfl|mem
        · simp [vp,sz]
        · have ne : i≠a := by rintro rfl; exact (List.nodup_cons.mp dn).1 mem
          simp [ne,(ok i mem).2,((ok i mem).1.trans sdiff_subset)]
      · intro i hi j hj ne; have avoid (x : I) (m : x ∈ ns) : Disjoint (t x) v :=
            Finset.disjoint_left.mpr (fun z hz hv => (mem_sdiff.mp ((ok x m).1 hz)).2 hv)
        rcases List.mem_cons.mp hi with rfl|mi <;> rcases List.mem_cons.mp hj with rfl|mj
        · exact (ne rfl).elim
        · simpa [Ne.symm ne] using (avoid j mj).symm
        · simpa [ne] using avoid i mi
        · have out := (List.nodup_cons.mp dn).1
          have ni : i≠a := by grind
          have nj : j≠a := by grind
          simpa [ni,nj] using pair i mi j mj ne
  have anyC (c : Nat) : (∃ t : I → Finset K, EqualTable pool t c) ↔ q*c≤pool.card := by
    constructor
    · rintro ⟨t,h⟩; have le : univ.biUnion t ⊆ pool := by simp [h.1]
      have sz := card_biUnion (s:=(univ : Finset I)) (t:=t) (by intro i _ j _ ne; exact h.2 i j ne)
      have bound := card_le_card le; rw [sz] at bound; simpa [q,(fun i => (h.1 i).2)] using bound
    · intro cap
      obtain ⟨t,ok,pair⟩ := pack (univ : Finset I).toList (Finset.nodup_toList _) pool c
        (by simpa [q] using cap)
      exact ⟨t,fun i => ok i (by simp),fun i j ne => pair i (by simp) j (by simp) ne⟩
  refine ⟨anyC,by have := Nat.mod_add_div pool.card q; omega,?_⟩
  intro c; constructor
  · rintro ⟨t,h,keep⟩; apply le_inf'; intro i _; have := card_le_card (keep i)
    simpa [(h.1 i).2] using this
  · intro cap
    choose t keep sz using fun i => exists_subset_card_eq (cap.trans (inf'_le _ (mem_univ i)))
    exact ⟨t,⟨fun i => ⟨(keep i).trans (sub i),sz i⟩,
      fun i j ne => (dis i j ne).mono (keep i) (keep j)⟩,keep⟩

/-- **The maximum number of accepted tickets is attained, including when it is zero.**
For $q>0$ labelled outputs, the sharp accepted count is $q\lfloor N/q\rfloor$ on an
$N$-ticket pool. Consequently no deterministic exact-uniform decoder discards fewer than
$N\bmod q$ tickets. Tickets not in any output cell are the discards.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, biased-coin simulation, Lemmas 7.14–7.15, pp. 124–125,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source discusses the simulation of
random coins. Proved here. -/
theorem sharp {K I : Type*} [Fintype I] [Nonempty I] [DecidableEq K] (pool : Finset K) :
    IsGreatest {n : Nat | ∃ (t : I → Finset K) (c : Nat),
      EqualTable pool t c ∧ n=(univ.biUnion t).card}
      (Fintype.card I*(pool.card/Fintype.card I)) := by
  classical
  let q := Fintype.card I; have pos : 0<q := Fintype.card_pos
  have law := (optimum pool (fun _ : I => (∅ : Finset K)) (by simp) (by simp)).1
  have total (t : I → Finset K) (c : Nat) (h : EqualTable pool t c) :
      (univ.biUnion t).card=q*c := by
    rw [card_biUnion (by intro i _ j _ ne; exact h.2 i j ne)]
    simp [q,fun i => (h.1 i).2]
  constructor
  · obtain ⟨t,h⟩ := (law (pool.card/q)).2 (Nat.mul_div_le _ _)
    exact ⟨t,_,h,(total t _ h).symm⟩
  · rintro n ⟨t,c,h,rfl⟩; rw [total t c h]; apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le pos).2; simpa [Nat.mul_comm] using (law c).1 ⟨t,h⟩

end TicketAbort
