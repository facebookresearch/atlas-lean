/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryCores

/-!
# Tests for minimizations and cores of conjunctive queries, and containment of unions

Queries over a binary relation `R` (relation `0`, schema `binR`), with variables
`x, y, z = 0, 1, 2`, following Example 16.3 of Arenas, Barceló, Libkin, Martens and Pieris:
* The Boolean `q₁ = Q() :- R(x, y), R(x, z)` has the cores `Q() :- R(x, y)` and
  `Q() :- R(x, z)`, which are minimizations of `q₁` and isomorphic to each other; `q₁` is not a
  minimization of itself. `q₁` and its core are equivalent but not isomorphic.
* The Boolean `q₂ = Q() :- R(x, y), R(y, z)` is its own core.
* `q₃ = Q(x, y, z) :- R(x, y), R(x, z)`, with all three variables in the head, is its own core.
* Controls: listing the atom `R(x, y)` twice gives size `1`, and that query is its own core; the
  query with the empty body is not admissible.

Unions over `binR`: `Q(x, x) :- R(x, x)` is contained in the union of
`Q(y, z) :- R(y, z), R(z, y)` and `Q(y, z) :- R(y, z)`, although the head lists `(x, x)` and
`(y, z)` have different patterns of repetitions; `Q(y, z) :- R(y, z)` is not contained in
`Q(x, x) :- R(x, x)`. Over a schema with a unary `R` and a binary `S`, the list of
`Q(x, x) :- R(x)` and `Q(y, z) :- S(y, z)` is not a union with a shared head list.
With unary relations `R` (relation `0`) and `S` (relation `1`), the union of `Q(x) :- R(x)` and
`Q(x) :- S(x)` is contained in the union of `Q(y) :- R(y)` and `Q(y) :- S(y)`, but not in
`Q(y) :- R(y)` alone: each left disjunct needs its own right witness.

Constants, which homomorphisms and isomorphisms fix, over `binR`:
* `Q() :- R(x, 0), R(x, y)` has the core `Q() :- R(x, 0)`, through `y ↦ 0`; its sub-body
  `Q() :- R(x, y)` is not a core, since no homomorphism sends the constant `0` to a variable.
* `Q() :- R(x, 0), R(x, 1)` is its own core: the constants block the fold that `q₁` allows.
* `Q() :- R(x, 0)` and `Q() :- R(x, 1)` are not isomorphic.
* `Q(x) :- R(x, 0)` is contained in the union of `Q(y) :- R(y, 1)` and `Q(y) :- R(y, 0)`, but
  not in `Q(y) :- R(y, 1)` alone.
* `Q(0) :- R(x, 0)`, with a constant in the head, is not admissible.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryCoresTests

open Cslib.Databases.ConjunctiveQueries Cslib.Databases.ConjunctiveQueries.WithConstants

/-- If every atom of `Q'` lies in `Q''.atoms` whenever `Q''` has the same head, a strictly
smaller atom set, and receives `Q'`, then no proper sub-atom-set target receives `Q'`. -/
private theorem min_of_forced (Q' : Query)
    (hforce : ∀ Q'' : Query, ∀ h : ℕ → Term, Q''.head = Q'.head → Q''.atoms ⊂ Q'.atoms →
      Hom Q' Q'' h → Q'.atoms ⊆ Q''.atoms) :
    ∀ Q'' : Query, Q''.head = Q'.head → Q''.atoms ⊂ Q'.atoms → ¬∃ h, Hom Q' Q'' h := by
  intro Q'' hhead hss hex
  obtain ⟨h, hh⟩ := hex
  have hsub := (Finset.ssubset_iff_subset_ne.mp hss).1
  have hsup := hforce Q'' h hhead hss hh
  exact (Finset.ssubset_iff_subset_ne.mp hss).2 (le_antisymm hsub hsup)

/-- The first components of two equal two-element argument lists agree. -/
private theorem fst_of_atom_eq {t₀ t₁ s₀ s₁ : Term} (h : (0, [t₀, t₁]) = (0, [s₀, s₁])) :
    t₀ = s₀ := by
  have e1 : [t₀, t₁] = [s₀, s₁] := by simpa using h
  exact (List.cons_eq_cons.mp e1).1

/-- The second components of two equal two-element argument lists agree. -/
private theorem snd_of_atom_eq {t₀ t₁ s₀ s₁ : Term} (h : (0, [t₀, t₁]) = (0, [s₀, s₁])) :
    t₁ = s₁ := by
  have e1 : [t₀, t₁] = [s₀, s₁] := by simpa using h
  exact (List.cons_eq_cons.mp (List.cons_eq_cons.mp e1).2).1

/-- The schema with one binary relation `R`, relation `0`. -/
def binR : Schema := ⟨{0}, fun _ => 2⟩

/-- `q₁ = Q() :- R(x, y), R(x, z)`. -/
def q₁ : Query := ⟨[], [(0, [.var 0, .var 1]), (0, [.var 0, .var 2])]⟩

/-- `Q() :- R(x, y)`. -/
def core₁ : Query := ⟨[], [(0, [.var 0, .var 1])]⟩

/-- `Q() :- R(x, z)`. -/
def core₁' : Query := ⟨[], [(0, [.var 0, .var 2])]⟩

/-- `q₁` is admissible over `binR`. -/
theorem admissible_q₁ : q₁.Admissible binR := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- `Q() :- R(x, y)` is a core of `q₁`, through `x ↦ x, y ↦ y, z ↦ y`. -/
theorem isCore_core₁ : IsCore core₁ q₁ := by
  have hhom : Hom q₁ core₁ (fun v => if v = 2 then .var 1 else .var v) := by
    unfold WithConstants.Hom
    decide
  refine ⟨rfl, by decide, ⟨_, hhom⟩, min_of_forced core₁ ?_⟩
  intro Q'' h _ hss hh
  have hF : (0, [(h 0), (h 1)]) ∈ Q''.atoms := by
    have m := hh.2 (0, [.var 0, .var 1]) (by decide)
    have m' : (0, [(h 0), (h 1)]) ∈ Q''.body := m
    exact List.mem_toFinset.mpr m'
  have hsub := (Finset.ssubset_iff_subset_ne.mp hss).1
  have hFeq : (0, [(h 0), (h 1)]) = (0, [.var 0, .var 1]) := by
    have hm := hsub hF
    have hm' : (0, [(h 0), (h 1)]) ∈ core₁.body := List.mem_toFinset.mp hm
    have e : (0, [(h 0), (h 1)]) ∈ [(0, [.var 0, .var 1])] := hm'
    simpa using e
  have ha1 : (0, [.var 0, .var 1]) ∈ Q''.atoms := by rw [← hFeq]; exact hF
  intro x hx
  have hx' : x ∈ core₁.body := List.mem_toFinset.mp hx
  have e : x ∈ [(0, [.var 0, .var 1])] := hx'
  have ex : x = (0, [.var 0, .var 1]) := by simpa using e
  rw [ex]
  exact ha1

/-- `Q() :- R(x, z)` is a core of `q₁`, through `x ↦ x, y ↦ z, z ↦ z`. -/
theorem isCore_core₁' : IsCore core₁' q₁ := by
  have hhom : Hom q₁ core₁' (fun v => if v = 1 then .var 2 else .var v) := by
    unfold WithConstants.Hom
    decide
  refine ⟨rfl, by decide, ⟨_, hhom⟩, min_of_forced core₁' ?_⟩
  intro Q'' h _ hss hh
  have hF : (0, [(h 0), (h 2)]) ∈ Q''.atoms := by
    have m := hh.2 (0, [.var 0, .var 2]) (by decide)
    have m' : (0, [(h 0), (h 2)]) ∈ Q''.body := m
    exact List.mem_toFinset.mpr m'
  have hsub := (Finset.ssubset_iff_subset_ne.mp hss).1
  have hFeq : (0, [(h 0), (h 2)]) = (0, [.var 0, .var 2]) := by
    have hm := hsub hF
    have hm' : (0, [(h 0), (h 2)]) ∈ core₁'.body := List.mem_toFinset.mp hm
    have e : (0, [(h 0), (h 2)]) ∈ [(0, [.var 0, .var 2])] := hm'
    simpa using e
  have ha1 : (0, [.var 0, .var 2]) ∈ Q''.atoms := by rw [← hFeq]; exact hF
  intro x hx
  have hx' : x ∈ core₁'.body := List.mem_toFinset.mp hx
  have e : x ∈ [(0, [.var 0, .var 2])] := hx'
  have ex : x = (0, [.var 0, .var 2]) := by simpa using e
  rw [ex]
  exact ha1

/-- `Q() :- R(x, y)` is a minimization of `q₁` over `binR`. -/
theorem isMinimization_core₁ : IsMinimization binR core₁ q₁ := by
  exact isCore_core₁.isMinimization admissible_q₁

/-- `q₁` is not a minimization of itself: `Q() :- R(x, y)` is equivalent with fewer atoms. -/
theorem not_isMinimization_q₁ : ¬ IsMinimization binR q₁ q₁ := by
  intro hmin
  have h1 : Hom core₁ q₁ Term.var := by
    unfold WithConstants.Hom
    decide
  have h2 : Hom q₁ core₁ (fun v => if v = 2 then .var 1 else .var v) := by
    unfold WithConstants.Hom
    decide
  have hequiv : Equivalent q₁ core₁ :=
    ⟨(contained_iff_hom q₁ core₁).mpr ⟨_, h1⟩, (contained_iff_hom core₁ q₁).mpr ⟨_, h2⟩⟩
  have hadm : core₁.Admissible binR := ⟨by decide, by decide, by decide, by decide⟩
  have hle := hmin.2.2 core₁ hadm hequiv
  have hq : q₁.size = 2 := by decide
  have hc : core₁.size = 1 := by decide
  omega

/-- The two cores of `q₁` are isomorphic. -/
theorem iso_core₁_core₁' : Iso core₁ core₁' := by
  exact IsCore.iso admissible_q₁ isCore_core₁ isCore_core₁'

/-- `q₁` and `Q() :- R(x, y)` are equivalent. -/
theorem equivalent_q₁_core₁ : Equivalent q₁ core₁ := by
  have h1 : Hom core₁ q₁ Term.var := by
    unfold WithConstants.Hom
    decide
  have h2 : Hom q₁ core₁ (fun v => if v = 2 then .var 1 else .var v) := by
    unfold WithConstants.Hom
    decide
  refine ⟨(contained_iff_hom q₁ core₁).mpr ⟨_, h1⟩, ?_⟩
  exact (contained_iff_hom core₁ q₁).mpr ⟨_, h2⟩

/-- `q₁` and `Q() :- R(x, y)` are not isomorphic: homomorphisms both ways do not give
isomorphism. -/
theorem not_iso_q₁_core₁ : ¬ Iso q₁ core₁ := by
  rintro ⟨h, g, hh, _, h1, _⟩
  have hv1 : q₁.HasVar 1 := Or.inr ⟨(0, [.var 0, .var 1]), by decide, by decide⟩
  have hv2 : q₁.HasVar 2 := Or.inr ⟨(0, [.var 0, .var 2]), by decide, by decide⟩
  obtain ⟨w₁, e1, f1⟩ := h1 1 hv1
  obtain ⟨w₂, e2, f2⟩ := h1 2 hv2
  have m1 : (0, [h 0, h 1]) ∈ core₁.body := hh.2 (0, [.var 0, .var 1]) (by decide)
  have m2 : (0, [h 0, h 2]) ∈ core₁.body := hh.2 (0, [.var 0, .var 2]) (by decide)
  have eq1 : (0, [h 0, h 1]) = (0, [.var 0, .var 1]) := by
    have e : (0, [h 0, h 1]) ∈ [(0, [.var 0, .var 1])] := m1
    simpa using e
  have eq2 : (0, [h 0, h 2]) = (0, [.var 0, .var 1]) := by
    have e : (0, [h 0, h 2]) ∈ [(0, [.var 0, .var 1])] := m2
    simpa using e
  have f1' : h 1 = .var 1 := snd_of_atom_eq eq1
  have f2' : h 2 = .var 1 := snd_of_atom_eq eq2
  have w1 : w₁ = 1 := by
    have e : Term.var w₁ = Term.var 1 := by rw [← e1, f1']
    simpa using e
  have w2 : w₂ = 1 := by
    have e : Term.var w₂ = Term.var 1 := by rw [← e2, f2']
    simpa using e
  rw [w1] at f1
  rw [w2] at f2
  have e : (Term.var 1 : Term) = Term.var 2 := by rw [← f1, f2]
  exact absurd e (by decide)

/-- `q₂ = Q() :- R(x, y), R(y, z)`. -/
def q₂ : Query := ⟨[], [(0, [.var 0, .var 1]), (0, [.var 1, .var 2])]⟩

/-- `q₂` is its own core. -/
theorem isCore_q₂ : IsCore q₂ q₂ := by
  refine ⟨rfl, Finset.Subset.rfl, ⟨_, Hom.refl q₂⟩, min_of_forced q₂ ?_⟩
  intro Q'' h _ hss hh
  have hsub := (Finset.ssubset_iff_subset_ne.mp hss).1
  have hcard2 : q₂.atoms.card = 2 := by decide
  have hle : Q''.atoms.card ≤ 1 := by
    have hlt := Finset.card_lt_card hss
    omega
  have hF1 : (0, [h 0, h 1]) ∈ Q''.atoms := by
    have m := hh.2 (0, [.var 0, .var 1]) (by decide)
    have m' : (0, [h 0, h 1]) ∈ Q''.body := m
    exact List.mem_toFinset.mpr m'
  have hF2 : (0, [h 1, h 2]) ∈ Q''.atoms := by
    have m := hh.2 (0, [.var 1, .var 2]) (by decide)
    have m' : (0, [h 1, h 2]) ∈ Q''.body := m
    exact List.mem_toFinset.mpr m'
  have heq : (0, [h 0, h 1]) = (0, [h 1, h 2]) :=
    (Finset.card_le_one.mp hle) _ hF1 _ hF2
  have hcases : (0, [h 0, h 1]) = (0, [.var 0, .var 1]) ∨
      (0, [h 0, h 1]) = (0, [.var 1, .var 2]) := by
    have h0 : (0, [h 0, h 1]) ∈ q₂.body := List.mem_toFinset.mp (hsub hF1)
    have h0' : (0, [h 0, h 1]) ∈ [(0, [.var 0, .var 1]), (0, [.var 1, .var 2])] := h0
    simpa using h0'
  rcases hcases with hc | hc
  · have f1 : h 1 = .var 1 := snd_of_atom_eq hc
    have e2 : (0, [h 1, h 2]) = (0, [.var 0, .var 1]) := by rw [← heq]; exact hc
    have f2 : h 1 = .var 0 := fst_of_atom_eq e2
    have e : (Term.var 1 : Term) = Term.var 0 := by rw [← f1, f2]
    exact absurd e (by decide)
  · have f1 : h 1 = .var 2 := snd_of_atom_eq hc
    have e2 : (0, [h 1, h 2]) = (0, [.var 1, .var 2]) := by rw [← heq]; exact hc
    have f2 : h 1 = .var 1 := fst_of_atom_eq e2
    have e : (Term.var 2 : Term) = Term.var 1 := by rw [← f1, f2]
    exact absurd e (by decide)

/-- `q₃ = Q(x, y, z) :- R(x, y), R(x, z)`. -/
def q₃ : Query := ⟨[.var 0, .var 1, .var 2], [(0, [.var 0, .var 1]), (0, [.var 0, .var 2])]⟩

/-- `q₃` is admissible over `binR`. -/
theorem admissible_q₃ : q₃.Admissible binR := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- `q₃` is its own core. -/
theorem isCore_q₃ : IsCore q₃ q₃ := by
  refine ⟨rfl, Finset.Subset.rfl, ⟨_, Hom.refl q₃⟩, min_of_forced q₃ ?_⟩
  intro Q'' h hhead hss hh
  have hheadEq : [h 0, h 1, h 2] = [.var 0, .var 1, .var 2] := by
    have e := hh.1
    rw [hhead] at e
    exact e
  have g1 := List.cons_eq_cons.mp hheadEq
  have g2 := List.cons_eq_cons.mp g1.2
  have g3 := List.cons_eq_cons.mp g2.2
  have f0 : h 0 = .var 0 := g1.1
  have f1 : h 1 = .var 1 := g2.1
  have f2 : h 2 = .var 2 := g3.1
  have ha1 : (0, [.var 0, .var 1]) ∈ Q''.atoms := by
    have m1 := hh.2 (0, [.var 0, .var 1]) (by decide)
    have m1' : (0, [h 0, h 1]) ∈ Q''.body := m1
    rw [f0, f1] at m1'
    exact List.mem_toFinset.mpr m1'
  have ha2 : (0, [.var 0, .var 2]) ∈ Q''.atoms := by
    have m2 := hh.2 (0, [.var 0, .var 2]) (by decide)
    have m2' : (0, [h 0, h 2]) ∈ Q''.body := m2
    rw [f0, f2] at m2'
    exact List.mem_toFinset.mpr m2'
  intro x hx
  have hx' : x ∈ q₃.body := List.mem_toFinset.mp hx
  have e : x ∈ [(0, [.var 0, .var 1]), (0, [.var 0, .var 2])] := hx'
  have ex : x = (0, [.var 0, .var 1]) ∨ x = (0, [.var 0, .var 2]) := by simpa using e
  rcases ex with rfl | rfl
  · exact ha1
  · exact ha2

/-- `Q() :- R(x, y), R(x, y)`: the atom `R(x, y)` listed twice. -/
def dup : Query := ⟨[], [(0, [.var 0, .var 1]), (0, [.var 0, .var 1])]⟩

/-- A repeated atom counts once: `Q() :- R(x, y), R(x, y)` has size `1`. -/
theorem size_dup : dup.size = 1 := by
  decide

/-- `Q() :- R(x, y), R(x, y)` is its own core. -/
theorem isCore_dup : IsCore dup dup := by
  refine ⟨rfl, Finset.Subset.rfl, ⟨_, Hom.refl dup⟩, min_of_forced dup ?_⟩
  intro Q'' h _ hss hh
  have hsub := (Finset.ssubset_iff_subset_ne.mp hss).1
  have hF : (0, [(h 0), (h 1)]) ∈ Q''.atoms := by
    have m := hh.2 (0, [.var 0, .var 1]) (by decide)
    have m' : (0, [(h 0), (h 1)]) ∈ Q''.body := m
    exact List.mem_toFinset.mpr m'
  have hFeq : (0, [(h 0), (h 1)]) = (0, [.var 0, .var 1]) := by
    have hm := hsub hF
    have hm' : (0, [(h 0), (h 1)]) ∈ dup.body := List.mem_toFinset.mp hm
    have e : (0, [(h 0), (h 1)]) ∈ [(0, [.var 0, .var 1]), (0, [.var 0, .var 1])] := hm'
    have ex : (0, [(h 0), (h 1)]) = (0, [.var 0, .var 1]) ∨
        (0, [(h 0), (h 1)]) = (0, [.var 0, .var 1]) := by simpa using e
    rcases ex with h | h
    · exact h
    · exact h
  have ha : (0, [.var 0, .var 1]) ∈ Q''.atoms := by rw [← hFeq]; exact hF
  intro x hx
  have hx' : x ∈ dup.body := List.mem_toFinset.mp hx
  have e : x ∈ [(0, [.var 0, .var 1]), (0, [.var 0, .var 1])] := hx'
  have ex : x = (0, [.var 0, .var 1]) ∨ x = (0, [.var 0, .var 1]) := by simpa using e
  rcases ex with rfl | rfl
  · exact ha
  · exact ha

/-- The query with the empty head and the empty body is not admissible over `binR`. -/
theorem not_admissible_empty : ¬ (⟨[], []⟩ : Query).Admissible binR := by
  exact fun h => h.body_ne_nil rfl

/-- `Q(x, x) :- R(x, x)`. -/
def diag : Query := ⟨[.var 0, .var 0], [(0, [.var 0, .var 0])]⟩

/-- `Q(y, z) :- R(y, z), R(z, y)`. -/
def sym : Query := ⟨[.var 1, .var 2], [(0, [.var 1, .var 2]), (0, [.var 2, .var 1])]⟩

/-- `Q(y, z) :- R(y, z)`. -/
def edge : Query := ⟨[.var 1, .var 2], [(0, [.var 1, .var 2])]⟩

/-- The single query `Q(x, x) :- R(x, x)` is a union over `binR` with head list `(x, x)`. -/
theorem ucqAdmissible_diag : UCQAdmissible binR [.var 0, .var 0] [diag] := by
  have hadm : diag.Admissible binR := ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨by simp, ?_, by simp [diag]⟩
  simpa using hadm

/-- `Q(y, z) :- R(y, z), R(z, y)` and `Q(y, z) :- R(y, z)` form a union over `binR` with head
list `(y, z)`. -/
theorem ucqAdmissible_sym_edge : UCQAdmissible binR [.var 1, .var 2] [sym, edge] := by
  have hs : sym.Admissible binR := ⟨by decide, by decide, by decide, by decide⟩
  have he : edge.Admissible binR := ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨by simp, ?_, ?_⟩
  · intro q hq
    rw [List.mem_cons, List.mem_cons, List.mem_nil_iff] at hq
    rcases hq with rfl | rfl | hfalse
    · exact hs
    · exact he
    · cases hfalse
  · intro q hq
    rw [List.mem_cons, List.mem_cons, List.mem_nil_iff] at hq
    rcases hq with rfl | rfl | hfalse
    · rfl
    · rfl
    · cases hfalse

/-- The single query `Q(y, z) :- R(y, z)` is a union over `binR` with head list `(y, z)`. -/
theorem ucqAdmissible_edge : UCQAdmissible binR [.var 1, .var 2] [edge] := by
  have hadm : edge.Admissible binR := ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨by simp, ?_, by simp [edge]⟩
  simpa using hadm

/-- `Q(x, x) :- R(x, x)` is contained in the union of `Q(y, z) :- R(y, z), R(z, y)` and
`Q(y, z) :- R(y, z)`. -/
theorem ucontained_diag : UContained [diag] [sym, edge] := by
  have hhom : Hom edge diag (fun _ => .var 0) := by
    unfold WithConstants.Hom
    decide
  refine (ucontained_iff_hom [diag] [sym, edge]).mpr ?_
  intro q hq
  have hq' : q = diag := by simpa using hq
  rw [hq']
  exact ⟨edge, by simp, _, hhom⟩

/-- `Q(y, z) :- R(y, z)` is not contained in `Q(x, x) :- R(x, x)`. -/
theorem not_ucontained_edge : ¬ UContained [edge] [diag] := by
  intro hU
  have hC := (ucontained_iff [edge] [diag]).mp hU
  obtain ⟨q', hq', hcon⟩ := hC edge (by simp)
  have hq'' : q' = diag := by simpa using hq'
  rw [hq''] at hcon
  obtain ⟨h, hh⟩ := (contained_iff_hom edge diag).mp hcon
  have e : [h 0, h 0] = [.var 1, .var 2] := hh.1
  have g1 : h 0 = .var 1 := (List.cons_eq_cons.mp e).1
  have g2 : h 0 = .var 2 := (List.cons_eq_cons.mp (List.cons_eq_cons.mp e).2).1
  have e2 : (Term.var 1 : Term) = Term.var 2 := by rw [← g1, g2]
  exact absurd e2 (by decide)

/-- The schema with a unary relation `R` (relation `0`) and a binary relation `S`
(relation `1`). -/
def unRbinS : Schema := ⟨{0, 1}, fun r => if r = 0 then 1 else 2⟩

/-- `Q(x, x) :- R(x)`. -/
def diagR : Query := ⟨[.var 0, .var 0], [(0, [.var 0])]⟩

/-- `Q(y, z) :- S(y, z)`. -/
def pairS : Query := ⟨[.var 1, .var 2], [(1, [.var 1, .var 2])]⟩

/-- Both `Q(x, x) :- R(x)` and `Q(y, z) :- S(y, z)` are admissible over `unRbinS`. -/
theorem admissible_diagR_pairS : diagR.Admissible unRbinS ∧ pairS.Admissible unRbinS := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The list of `Q(x, x) :- R(x)` and `Q(y, z) :- S(y, z)` has no shared head list, so it is not
a union in the sense of `UCQAdmissible`, although both heads have length `2`. -/
theorem not_ucqAdmissible_diagR_pairS : ¬ ∃ H, UCQAdmissible unRbinS H [diagR, pairS] := by
  rintro ⟨H, hU⟩
  have e1 := hU.head_eq diagR (by simp)
  have e2 := hU.head_eq pairS (by simp)
  have e : [Term.var 0, Term.var 0] = [Term.var 1, Term.var 2] := e1.trans e2.symm
  exact absurd e (by decide)

/-- `Q() :- R(x, 0), R(x, y)`. -/
def qc₁ : Query := ⟨[], [(0, [.var 0, .const 0]), (0, [.var 0, .var 1])]⟩

/-- `Q() :- R(x, 0)`. -/
def cc₀ : Query := ⟨[], [(0, [.var 0, .const 0])]⟩

/-- `Q() :- R(x, 1)`. -/
def cc₁ : Query := ⟨[], [(0, [.var 0, .const 1])]⟩

/-- `Q() :- R(x, 0)` is a core of `Q() :- R(x, 0), R(x, y)`, through `x ↦ x, y ↦ 0`. -/
theorem isCore_cc₀ : IsCore cc₀ qc₁ := by
  have hhom : Hom qc₁ cc₀ (fun v => if v = 1 then .const 0 else .var v) := by
    unfold WithConstants.Hom
    decide
  refine ⟨rfl, by decide, ⟨_, hhom⟩, min_of_forced cc₀ ?_⟩
  intro Q'' h _ hss hh
  have hF : (0, [h 0, .const 0]) ∈ Q''.atoms := by
    have m := hh.2 (0, [.var 0, .const 0]) (by decide)
    have m' : (0, [h 0, .const 0]) ∈ Q''.body := m
    exact List.mem_toFinset.mpr m'
  have hsub := (Finset.ssubset_iff_subset_ne.mp hss).1
  have hFeq : (0, [h 0, .const 0]) = (0, [.var 0, .const 0]) := by
    have hm := hsub hF
    have hm' : (0, [h 0, .const 0]) ∈ cc₀.body := List.mem_toFinset.mp hm
    have e : (0, [h 0, .const 0]) ∈ [(0, [.var 0, .const 0])] := hm'
    simpa using e
  have ha1 : (0, [.var 0, .const 0]) ∈ Q''.atoms := by rw [← hFeq]; exact hF
  intro x hx
  have hx' : x ∈ cc₀.body := List.mem_toFinset.mp hx
  have e : x ∈ [(0, [.var 0, .const 0])] := hx'
  have ex : x = (0, [.var 0, .const 0]) := by simpa using e
  rw [ex]
  exact ha1

/-- `Q() :- R(x, y)` is not a core of `Q() :- R(x, 0), R(x, y)`: a homomorphism fixes the
constant `0`, so it cannot send `R(x, 0)` to `R(x, y)`. -/
theorem not_isCore_core₁_qc₁ : ¬ IsCore core₁ qc₁ := by
  rintro ⟨-, -, ⟨h, hh⟩, -⟩
  have m : (0, [h 0, Term.const 0]) ∈ core₁.body := hh.2 (0, [.var 0, .const 0]) (by decide)
  have e : (0, [h 0, Term.const 0]) ∈ [(0, [Term.var 0, Term.var 1])] := m
  simp at e

/-- `Q() :- R(x, 0), R(x, 1)`. -/
def qc₂ : Query := ⟨[], [(0, [.var 0, .const 0]), (0, [.var 0, .const 1])]⟩

/-- `Q() :- R(x, 0), R(x, 1)` is its own core: a homomorphism fixes the constants `0` and `1`,
so it cannot fold one atom onto the other as it does for `q₁`. -/
theorem isCore_qc₂ : IsCore qc₂ qc₂ := by
  refine ⟨rfl, Finset.Subset.rfl, ⟨_, Hom.refl qc₂⟩, min_of_forced qc₂ ?_⟩
  intro Q'' h _ hss hh
  have hcard2 : qc₂.atoms.card = 2 := by decide
  have hle : Q''.atoms.card ≤ 1 := by
    have hlt := Finset.card_lt_card hss
    omega
  have hF1 : (0, [h 0, .const 0]) ∈ Q''.atoms := by
    have m := hh.2 (0, [.var 0, .const 0]) (by decide)
    have m' : (0, [h 0, .const 0]) ∈ Q''.body := m
    exact List.mem_toFinset.mpr m'
  have hF2 : (0, [h 0, .const 1]) ∈ Q''.atoms := by
    have m := hh.2 (0, [.var 0, .const 1]) (by decide)
    have m' : (0, [h 0, .const 1]) ∈ Q''.body := m
    exact List.mem_toFinset.mpr m'
  have heq : (0, [h 0, .const 0]) = (0, [h 0, .const 1]) :=
    (Finset.card_le_one.mp hle) _ hF1 _ hF2
  simp at heq

/-- `Q() :- R(x, 0)` and `Q() :- R(x, 1)` are not isomorphic: a homomorphism fixes the
constants, so none sends `R(x, 0)` to `R(x, 1)`. -/
theorem not_iso_cc₀_cc₁ : ¬ Iso cc₀ cc₁ := by
  rintro ⟨h, _, hh, -, -, -⟩
  have m : (0, [h 0, Term.const 0]) ∈ cc₁.body := hh.2 (0, [.var 0, .const 0]) (by decide)
  have e : (0, [h 0, Term.const 0]) ∈ [(0, [Term.var 0, Term.const 1])] := m
  simp at e

/-- `Q(x) :- R(x, 0)`. -/
def sel₀ : Query := ⟨[.var 0], [(0, [.var 0, .const 0])]⟩

/-- `Q(y) :- R(y, 1)`. -/
def sel₁' : Query := ⟨[.var 1], [(0, [.var 1, .const 1])]⟩

/-- `Q(y) :- R(y, 0)`. -/
def sel₀' : Query := ⟨[.var 1], [(0, [.var 1, .const 0])]⟩

/-- `Q(x) :- R(x, 0)` is contained in the union of `Q(y) :- R(y, 1)` and `Q(y) :- R(y, 0)`,
via the homomorphism `y ↦ x` from the second disjunct to the left query. -/
theorem ucontained_sel₀ : UContained [sel₀] [sel₁', sel₀'] := by
  have hhom : Hom sel₀' sel₀ (fun _ => .var 0) := by
    unfold WithConstants.Hom
    decide
  refine (ucontained_iff_hom [sel₀] [sel₁', sel₀']).mpr ?_
  intro q hq
  have hq' : q = sel₀ := by simpa using hq
  rw [hq']
  exact ⟨sel₀', by simp, _, hhom⟩

/-- `Q(x) :- R(x, 0)` is not contained in `Q(y) :- R(y, 1)`: a homomorphism fixes the
constants, so it cannot send `R(y, 1)` to `R(x, 0)`. -/
theorem not_ucontained_sel₀ : ¬ UContained [sel₀] [sel₁'] := by
  intro hU
  obtain ⟨q', hq', h, hh⟩ := (ucontained_iff_hom [sel₀] [sel₁']).mp hU sel₀ (by simp)
  have hq'' : q' = sel₁' := by simpa using hq'
  rw [hq''] at hh
  have m : (0, [h 1, Term.const 1]) ∈ sel₀.body := hh.2 (0, [.var 1, .const 1]) (by decide)
  have e : (0, [h 1, Term.const 1]) ∈ [(0, [Term.var 0, Term.const 0])] := m
  simp at e

/-- `Q(x) :- R(x)`, over relation `0` read as a unary `R`. -/
def selR : Query := ⟨[.var 0], [(0, [.var 0])]⟩

/-- `Q(x) :- S(x)`, over relation `1` read as a unary `S`. -/
def selS : Query := ⟨[.var 0], [(1, [.var 0])]⟩

/-- `Q(y) :- R(y)`. -/
def selR' : Query := ⟨[.var 1], [(0, [.var 1])]⟩

/-- `Q(y) :- S(y)`. -/
def selS' : Query := ⟨[.var 1], [(1, [.var 1])]⟩

/-- The union of `Q(x) :- R(x)` and `Q(x) :- S(x)` is contained in the union of `Q(y) :- R(y)`
and `Q(y) :- S(y)`: each left disjunct has its own right witness, and no single right disjunct
contains both left disjuncts. -/
theorem ucontained_selR_selS : UContained [selR, selS] [selR', selS'] := by
  have hR : Hom selR' selR (fun _ => .var 0) := by
    unfold WithConstants.Hom
    decide
  have hS : Hom selS' selS (fun _ => .var 0) := by
    unfold WithConstants.Hom
    decide
  refine (ucontained_iff_hom [selR, selS] [selR', selS']).mpr ?_
  intro q hq
  rw [List.mem_cons, List.mem_cons, List.mem_nil_iff] at hq
  rcases hq with rfl | rfl | hfalse
  · exact ⟨selR', by simp, _, hR⟩
  · exact ⟨selS', by simp, _, hS⟩
  · cases hfalse

/-- The union of `Q(x) :- R(x)` and `Q(x) :- S(x)` is not contained in `Q(y) :- R(y)` alone:
no homomorphism sends the `R`-atom of `Q(y) :- R(y)` to the `S`-atom of `Q(x) :- S(x)`. -/
theorem not_ucontained_selR_selS : ¬ UContained [selR, selS] [selR'] := by
  intro hU
  obtain ⟨q', hq', h, hh⟩ := (ucontained_iff_hom [selR, selS] [selR']).mp hU selS (by simp)
  have hq'' : q' = selR' := by simpa using hq'
  rw [hq''] at hh
  have m : (0, [h 1]) ∈ selS.body := hh.2 (0, [.var 1]) (by decide)
  have e : (0, [h 1]) ∈ [(1, [Term.var 0])] := m
  simp at e

/-- `Q(0) :- R(x, 0)`, with the constant `0` in the head. -/
def headConst : Query := ⟨[.const 0], [(0, [.var 0, .const 0])]⟩

/-- `Q(0) :- R(x, 0)` is not admissible over `binR`: every head term must be a variable. -/
theorem not_admissible_headConst : ¬ headConst.Admissible binR := by
  intro h
  have e := h.head_isVar (.const 0) (by decide)
  exact absurd e (by decide)

/-- `q₁` has a core, and each of its cores is a minimization of `q₁` over `binR`. -/
example : (∃ Q', IsCore Q' q₁) ∧ ∀ Q', IsCore Q' q₁ → IsMinimization binR Q' q₁ :=
  exists_isCore_and_isMinimization admissible_q₁

end Cslib.Databases.ConjunctiveQueryCoresTests
