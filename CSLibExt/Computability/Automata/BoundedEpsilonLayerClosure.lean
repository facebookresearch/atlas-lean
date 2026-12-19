/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Synchronous layers of epsilon reachability -/

@[expose] public section
namespace SilentLayers

/-- **Retain active states and add targets of one silent edge.**
All tests read the previous active set, so a chain of several silent edges may require
several rounds, regardless of enumeration order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.3, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
is a finite layer of the lecture's epsilon-reach computation. -/
def layer {Q : Type*} [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) (s : Finset Q) :=
  s ∪ Finset.univ.filter (fun y => ∃ x ∈ s, edge x y=true)

/-- **Compute bounded silent closure by iterating synchronous expansions.**
Zero passes keep the seed set. Each nonstationary pass discovers at least one new state;
no assumption about absence of silent cycles or uniqueness of paths is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.3, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
realizes the iterative finite closure used in the text's construction. -/
def reach {Q : Type*} [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) : Nat → Finset Q → Finset Q
  | 0,s => s | n+1,s => reach edge n (layer edge s)

/-- **The initially absent state count suffices for agreement with unbounded silent reach.**
Take a finite epsilon automaton and a Boolean test specifying exactly its silent edges.
Beginning with any seed set, the bounded iteration at any budget at least the number of
unseen states gives exactly the native epsilon closure. On an increasing chain of $m+1$
states seeded at its first state, all $m$ effective passes can be required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.3, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
lecture defines closure by silent paths; the missing-state budget and sharp chain behavior are
quantified here for simultaneous passes. -/
theorem saturation {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : εNFA A Q) (e : Q → Q → Bool)
    (exactEdge : ∀ x y, e x y = true ↔ y ∈ M.step x none) (n : Nat) (s : Finset Q)
    (budget : Fintype.card Q - s.card ≤ n) : (reach e n s : Set Q)=M.εClosure s := by
  have keep (u : Finset Q) : u ⊆ layer e u := Finset.subset_union_left
  have sat (u : Finset Q) : M.εClosure (layer e u : Set Q)=M.εClosure u := by
    apply Set.Subset.antisymm
    · apply M.εClosure_min
      · intro x hx
        rcases Finset.mem_union.mp hx with m|m
        · exact M.subset_εClosure _ m
        · obtain ⟨y,hy,ey⟩ := (Finset.mem_filter.mp m).2
          exact M.mem_εClosure_of_mem_step ((exactEdge ..).1 ey) (M.subset_εClosure _ hy)
      · exact fun _ h _ j => M.mem_εClosure_of_mem_step j h
    · apply M.εClosure_min
      · exact fun _ h => M.subset_εClosure _ (keep _ h)
      · exact fun _ h _ j => M.mem_εClosure_of_mem_step j h
  induction n generalizing s with
  | zero =>
    have lim := Finset.card_le_univ s
    have all : s=Finset.univ := Finset.eq_univ_of_card s (by omega)
    simp [reach,all]
  | succ n ih =>
    by_cases fixed : layer e s=s
    · have stable (k : Nat) : reach e k s=s := by induction k <;> simp_all [reach]
      rw [stable]; apply Set.Subset.antisymm (M.subset_εClosure _); apply M.εClosure_min (by rfl)
      intro x hx y hy; have ey := (exactEdge ..).2 hy
      rw [←fixed]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,⟨x,hx,ey⟩⟩)
    · have less : s.card<(layer e s).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨keep _,Ne.symm fixed⟩)
      rw [reach,ih (layer e s) (by omega),sat]

/-- **A directed chain advances its active initial interval by exactly one per pass.**
On positions zero through $m$, take a silent edge precisely from $i$ to $i+1$. From the
singleton zero the active states after $k$ passes are exactly the positions at most $k$.
Hence the final position is absent for every $k<m$ and present at $k=m$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.3, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
explicit family witnesses the sharpness of the bounded closure estimate. -/
theorem chain (m k : Nat) (i : Fin (m + 1)) :
    i ∈ reach (fun x y : Fin (m + 1) => decide (y.val=x.val+1)) k {0} ↔ i.val ≤ k := by
  let e := fun x y : Fin (m + 1) => decide (y.val=x.val+1)
  have step (l) : layer e (Finset.univ.filter (fun j : Fin (m + 1) => j.val ≤ l))=
      Finset.univ.filter (fun j : Fin (m + 1) => j.val ≤ l+1) := by
    ext j; simp only [layer,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      decide_eq_true_eq,e]; constructor <;> intro h
    · rcases h with h|⟨a,ha,eq⟩ <;> omega
    · by_cases z : j.val=0
      · exact Or.inl (by omega)
      · exact Or.inr ⟨⟨j.val-1,by omega⟩,by change j.val-1 ≤ l; omega,
          by change j.val=j.val-1+1; omega⟩
  have formula (b l : Nat) : reach e b (Finset.univ.filter (fun j : Fin (m + 1) => j.val ≤ l))=
      Finset.univ.filter (fun j : Fin (m + 1) => j.val ≤ l+b) := by
    induction b generalizing l with
    | zero => simp [reach]
    | succ b ih => rw [reach,step,ih]; congr 1; funext j; congr 1; omega
  have start : ({0}:Finset (Fin (m + 1)))=Finset.univ.filter (fun j => j.val ≤ 0) := by ext j; simp
  change i ∈ reach e k {0} ↔ _; rw [start,formula]; simp

end SilentLayers
