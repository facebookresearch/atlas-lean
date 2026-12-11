/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Peelable static payload dictionaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan gives a lookup
construction based on an injective hash. The additive cell representation and uniqueness under a
peel certificate are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PeelableHashPayloadTables
open Finset
variable {V G : Type*} [DecidableEq V] [AddCommGroup G]

/-- **Peel rows with pivots.** A row names its first cell and a set of other cells.
The pivot must not occur among its own other cells or anywhere in later rows. This is
a certificate for backward substitution, not a probabilistic claim that peeling succeeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan discusses
collision-free static hashing. This triangular certificate for additive cell queries is derived
here. -/
def Valid : List (V × Finset V) → Prop
  | [] => True
  | (v,S)::L => v ∉ S ∧ (∀ r ∈ L, v ≠ r.1 ∧ v ∉ r.2) ∧ Valid L

/-- **Read a row.** Add the value at the pivot to the values of the other cells. For the
additive group of bits this is xor; for any abelian group the same storage rule works.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. The book compares a
single stored key. This multi-cell payload readout is local. -/
def readRow (m : V → G) (r : V × Finset V) := m r.1 + ∑ i ∈ r.2,m i

omit [DecidableEq V] in
/-- **Unique additive table with specified free cells.** Given a finite valid peel list
and arbitrary group-valued row payloads, there exists a unique cell table returning each
payload and agreeing with the prescribed background on every nonpivot. The proof solves
later rows first, then sets the current pivot by subtraction. No finiteness assumption on
the ambient cell type or payload group is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan's static
dictionary construction requires no collisions. This solvability statement instead allows
overlapping tables with private pivots in removal order. -/
theorem solve (L : List (V × Finset V)) (ok : Valid L) (b : V → G) (f : V → G) :
    ∃! m : V → G, (∀ r ∈ L, readRow m r=b r.1) ∧ (∀ v, v ∉ L.map Prod.fst → m v=f v) := by
  classical
  induction L generalizing f with
  | nil => exact ⟨f,by simp,fun m h ↦ funext fun i ↦ h.2 i (by simp)⟩
  | cons r L ih =>
    obtain ⟨v,S⟩ := r; obtain ⟨notin,apart,tail⟩ := ok
    obtain ⟨m,⟨sat,free⟩,uniq⟩ := ih tail f
    let value := b v - ∑ i ∈ S,m i; let u := Function.update m v value
    have other i (h : i ≠ v) : u i=m i := Function.update_of_ne h ..
    have unchanged (x y : V → G) (off : ∀ i, i ≠ v → x i=y i) (r) (hr : r ∈ L) :
        readRow x r=readRow y r := by
      obtain ⟨p,t⟩ := apart r hr; unfold readRow; rw [off r.1 p.symm]; congr 1
      exact sum_congr rfl fun i hi ↦ off i (fun e ↦ t (e ▸ hi))
    have sumU : (∑ i ∈ S,u i) = ∑ i ∈ S,m i :=
      sum_congr rfl fun i hi ↦ other i (fun e ↦ notin (e ▸ hi))
    refine ⟨u,⟨?_,?_⟩,?_⟩
    · intro r hr; rcases List.mem_cons.mp hr with rfl|hr
      · change u v+∑ i ∈ S,u i=b v; rw [sumU]; simp [u,value]
      · exact (unchanged u m other r hr).trans (sat r hr)
    · intro i h; simp only [List.map_cons,List.mem_cons,not_or] at h; rw [other _ h.1,free _ h.2]
    · intro x hx
      let y := Function.update x v (f v)
      have off i (h : i ≠ v) : y i=x i := Function.update_of_ne h ..
      have eq : y=m := uniq y ⟨
        fun r hr ↦ (unchanged y x off r hr).trans (hx.1 r (List.mem_cons_of_mem _ hr)),by
        intro i hi; by_cases e : i=v
        · simp [y,e]
        · rw [off i e]; exact hx.2 i (by simp [e,hi])⟩
      have others i (ne : i ≠ v) : x i=m i := (off i ne).symm.trans (congrFun eq i)
      funext i; by_cases e : i=v
      · subst i; have a := hx.1 (v,S) (by simp); change x v+∑ i ∈ S,x i=b v at a
        have same : (∑ i ∈ S,x i) = ∑ i ∈ S,m i :=
          sum_congr rfl fun j hj ↦ others j (fun e ↦ notin (e ▸ hj))
        rw [same] at a; simpa only [u,value,Function.update_self] using eq_sub_of_add_eq a
      · exact (others i e).trans (other i e).symm

end MathlibExt.Combinatorics.PeelableHashPayloadTables
