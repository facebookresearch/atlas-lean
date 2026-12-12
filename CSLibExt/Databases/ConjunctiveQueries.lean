/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Sections

/-!
# Conjunctive queries and the Chandra-Merlin theorem

A conjunctive query `CQ` over the variables `ℕ` has a head tuple and a body of atoms
`(relation, argument tuple)`; a database `DB` gives each relation name a finite set of tuples over
`ℕ`. An assignment `σ : Assign` satisfies the body of `Q` in `D` (`Satisfies`) when every body atom,
instantiated by `σ`, is a fact of `D`.

* `Contained Q Q'`: on every database, every satisfying assignment of `Q` is matched by a
  satisfying assignment of `Q'` with the same head tuple (answer-set containment, read at the
  level of assignments).
* `Hom Q' Q h`: `h` maps the head of `Q'` onto the head of `Q` and every body atom of `Q'` to a
  body atom of `Q`.
* `canonDB Q`: the canonical database of `Q`, with one fact per body atom.
* `contained_iff_hom`: `Q` is contained in `Q'` exactly when some homomorphism maps `Q'` to `Q`.
* `contained_iff_exists_hom_into_vars`, `decidableContained`: it suffices to search the finitely
  many maps from the variables of `Q'` to the variables of `Q`, so containment is decidable.

## References

* A. K. Chandra and P. M. Merlin, *Optimal implementation of conjunctive queries in relational
  data bases*, Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC), 1977.
* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, Section 6.2.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

/-- A conjunctive query over variables `ℕ`: a head tuple and a
body of atoms `(relation, argument tuple)`. -/
structure CQ where
  head : List ℕ
  body : List (ℕ × List ℕ)

/-- A database: for each relation name `ℕ`, a finite set of tuples; infinitely many relation
names may be nonempty. Domains are `ℕ` throughout. -/
abbrev DB := ℕ → Finset (List ℕ)

/-- An assignment of variables extends to terms (variables
only, no constants in this fragment). -/
abbrev Assign := ℕ → ℕ

/-- An assignment satisfies the body in the database. -/
def Satisfies (D : DB) (q : CQ) (σ : Assign) : Prop :=
  ∀ a ∈ q.body, (a.2.map σ) ∈ D a.1

/-- Query containment in assignment form: on every database,
every satisfying assignment of `Q` can be matched by a
satisfying assignment of `Q'` producing the same head tuple.
This is the assignment-level reading of `Ans Q D ⊆ Ans Q' D`
for the answer-set semantics. -/
def Contained (Q Q' : CQ) : Prop :=
  ∀ (D : DB) (σ : Assign), Satisfies D Q σ →
    ∃ τ : Assign, Satisfies D Q' τ ∧ Q'.head.map τ = Q.head.map σ

/-- A homomorphism from `Q'` to `Q`: maps variables so that
the head is preserved and every body atom of `Q'` maps to a
body atom of `Q`. -/
def Hom (Q' Q : CQ) (h : ℕ → ℕ) : Prop :=
  Q'.head.map h = Q.head ∧
    ∀ a ∈ Q'.body, (a.1, a.2.map h) ∈ Q.body

/-- The canonical database of `Q`: each body atom becomes a
fact, with variables as domain elements. -/
def canonDB (Q : CQ) : DB :=
  fun r => ((Q.body.filter (fun a => a.1 = r)).map
    (fun a => a.2)).toFinset

/-- Chandra-Merlin: containment iff there is a homomorphism
from `Q'` to `Q` mapping head to head. -/
theorem contained_iff_hom (Q Q' : CQ) :
    Contained Q Q' ↔ ∃ h, Hom Q' Q h := by
  constructor
  · -- (=>): containment yields a homomorphism, via the canonical database.
    intro hC
    have hid : Satisfies (canonDB Q) Q id := by
      intro a ha
      show (a.2.map id) ∈ canonDB Q a.1
      rw [List.map_id]
      unfold canonDB
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨a, by simp [ha], rfl⟩
    obtain ⟨τ, hτ, hhead⟩ := hC (canonDB Q) id hid
    refine ⟨τ, ?_, ?_⟩
    · rw [List.map_id] at hhead
      exact hhead
    · intro a ha
      have hmem := hτ a ha
      unfold canonDB at hmem
      rw [List.mem_toFinset, List.mem_map] at hmem
      obtain ⟨b, hbmem, hb2⟩ := hmem
      simp only [List.mem_filter] at hbmem
      obtain ⟨hbQ, hbeq⟩ := hbmem
      have hbeq' : b.1 = a.1 := of_decide_eq_true hbeq
      have heq : (a.1, a.2.map τ) = b := Prod.ext_iff.mpr ⟨hbeq'.symm, hb2.symm⟩
      rw [heq]
      exact hbQ
  · -- (<=): a homomorphism yields containment, via `τ = σ ∘ h`.
    rintro ⟨h, hhead, hbody⟩ D σ hσ
    refine ⟨σ ∘ h, ?_, ?_⟩
    · intro a ha
      have hmem : ((a.2.map h).map σ) ∈ D a.1 := hσ _ (hbody a ha)
      rwa [List.map_map] at hmem
    · rw [← List.map_map, hhead]

/-- The variables of a conjunctive query: those of its head, then those of its body atoms, in
order and with repetitions. -/
def CQ.vars (Q : CQ) : List ℕ := Q.head ++ Q.body.flatMap (·.2)

/-- A variable of `Q` occurs in its head or in the argument tuple of one of its body atoms. -/
theorem CQ.mem_vars {Q : CQ} {v : ℕ} : v ∈ Q.vars ↔ v ∈ Q.head ∨ ∃ a ∈ Q.body, v ∈ a.2 := by
  simp [CQ.vars, List.mem_flatMap]

/-- Whether `h` is a homomorphism from `Q'` to `Q` depends only on the values of `h` at the
variables of `Q'`. -/
theorem hom_congr {Q' Q : CQ} {h h' : ℕ → ℕ} (hh : ∀ v ∈ Q'.vars, h v = h' v)
    (H : Hom Q' Q h) : Hom Q' Q h' := by
  obtain ⟨hhead, hbody⟩ := H
  refine ⟨?_, fun a ha => ?_⟩
  · rw [← hhead]
    exact List.map_congr_left fun v hv => (hh v (CQ.mem_vars.2 (Or.inl hv))).symm
  · have hmap : a.2.map h' = a.2.map h :=
      List.map_congr_left fun v hv => (hh v (CQ.mem_vars.2 (Or.inr ⟨a, ha, hv⟩))).symm
    rw [hmap]
    exact hbody a ha

/-- A homomorphism from `Q'` to `Q` sends every variable of `Q'` to a variable of `Q`. -/
theorem apply_mem_vars_of_hom {Q' Q : CQ} {h : ℕ → ℕ} (H : Hom Q' Q h) {v : ℕ}
    (hv : v ∈ Q'.vars) : h v ∈ Q.vars := by
  rcases CQ.mem_vars.1 hv with hv | ⟨a, ha, hv⟩
  · rw [CQ.mem_vars, ← H.1]
    exact Or.inl (List.mem_map_of_mem hv)
  · exact CQ.mem_vars.2 (Or.inr ⟨(a.1, a.2.map h), H.2 a ha, List.mem_map_of_mem hv⟩)

/-- The variable map given by two lists: the first occurrence of `v` in `xs` selects the entry of
`ys` at the same position, and a variable with no such entry is left unchanged. -/
def lookupMap : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, y :: ys, v => if v = x then y else lookupMap xs ys v
  | _, _, v => v

/-- Reading back the values of `h` along `xs`: at every variable in `xs`, the map given by `xs`
and `xs.map h` agrees with `h`. -/
theorem lookupMap_map (h : ℕ → ℕ) {xs : List ℕ} {v : ℕ} (hv : v ∈ xs) :
    lookupMap xs (xs.map h) v = h v := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [List.map_cons, lookupMap]
    split_ifs with hvx
    · rw [hvx]
    · exact ih ((List.mem_cons.1 hv).resolve_left hvx)

/-- **Containment of conjunctive queries by a finite search over variable maps.** The query `Q`
is contained in `Q'` exactly when, for some choice of a variable of `Q` for each variable of `Q'`,
the map making these choices is a homomorphism from `Q'` to `Q`. Compare Abiteboul, Hull and
Vianu, *Foundations of Databases*, Theorem 6.2.3, p. 117; the finite search over variable maps is
derived here. -/
theorem contained_iff_exists_hom_into_vars (Q Q' : CQ) :
    Contained Q Q' ↔ ∃ ys ∈ (Q'.vars.dedup.map fun _ => Q.vars).sections,
      Hom Q' Q (lookupMap Q'.vars.dedup ys) := by
  rw [contained_iff_hom]
  constructor
  · rintro ⟨h, H⟩
    refine ⟨Q'.vars.dedup.map h, ?_, hom_congr (fun v hv => ?_) H⟩
    · rw [List.mem_sections, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
        List.forall₂_same]
      exact fun v hv => apply_mem_vars_of_hom H (List.mem_dedup.1 hv)
    · exact (lookupMap_map h (List.mem_dedup.2 hv)).symm
  · rintro ⟨ys, -, H⟩
    exact ⟨_, H⟩

/-- Whether a given map is a homomorphism between two conjunctive queries is decidable. -/
instance decidableHom (Q' Q : CQ) (h : ℕ → ℕ) : Decidable (Hom Q' Q h) := by
  unfold Hom
  infer_instance

/-- **Containment of conjunctive queries is decidable.** Compare Abiteboul, Hull and Vianu,
*Foundations of Databases*, Theorem 6.2.3, p. 117, and the remark on p. 118. -/
instance decidableContained (Q Q' : CQ) : Decidable (Contained Q Q') :=
  decidable_of_iff _ (contained_iff_exists_hom_into_vars Q Q').symm

end Cslib.Databases.ConjunctiveQueries
