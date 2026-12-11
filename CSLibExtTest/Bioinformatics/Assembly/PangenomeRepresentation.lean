/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.PangenomeRepresentation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for `k`-complete, `k`-faithful pangenome representations

Fixtures over `Bool` (`A = false`, `B = true`): the strings `S₀ = {AB, AAAB}` with three
variation graphs, `G₁` (`x = AB`, `y = AA`, paths `[x]` and `[y, x]`), the singular `G₂` (paths
`[a, b]` and `[a, a, a, b]`) and its relabelling `G₃`; the string `ABBA` with its hand-built de
Bruijn graph `Gd` of length `2`, the variant `Gbad` with a non-overlapping edge, the graph `Gdup`
with a repeated label and the one-vertex graph `Gu`.

Executed checks (`decide` on the kernel): paths, singular and de Bruijn graphs (and each failure);
both spellings and interval maps, `prefixLength` and `letterPositions`; four extensions that are
not subpath compatible (empty intervals, intervals outside the spelled word, a wrong de Bruijn
spelling, a non-injective interval map) and a direct proof that `vgExtension Gu` is; the four
representations and one failure of each representation condition; common `k`-mers; aligned and
loose reflection, including the window pair `AA`, `AA` of `AAAB` that `G₁` reflects only loosely
and the empty windows at a string end; `k`-completeness for `k = 0, 1, 2`; direct and chained
`k`-extendability, an isolated occurrence at `k = 3` that makes `G₂` not `3`-faithful, and the
`2`-faithfulness of `G₂` and `G₃`; the non-equivalence of `G₁` and `G₂` and the equivalence of `G₂`
and `G₃` checked over every window; merged and `k`-linked letter positions; overlapping
intervals; the merged variation graph of `S₀` at `2` (its letters, its classes, its spelled paths
and its edges); and the de Bruijn graph of `ABBA` (its windows, spelling and edges). Closed
checks: every theorem of the module instantiated on these fixtures.
-/

set_option linter.privateModule false

namespace Cslib.Bioinformatics.Assembly.PangenomeRepresentation

/-! ### Fixtures (letters `A = false`, `B = true`) -/

/-- The strings `{AB, AAAB}`. -/
def S₀ : Fin 2 → List Bool := ![[false, true], [false, false, false, true]]

/-- A variation graph for `S₀`: vertex `x = true` labelled `AB`, vertex `y = false` labelled `AA`,
one edge `y → x`. -/
def G₁ : StringGraph Bool Bool where
  Adj u w := u = false ∧ w = true
  label u := if u then [false, true] else [false, false]
  label_ne_nil u := by cases u <;> simp

instance : DecidableRel G₁.Adj := fun u w => inferInstanceAs (Decidable (u = false ∧ w = true))

/-- The string paths `[x]` and `[y, x]` of `G₁`. -/
def π₁ : Fin 2 → List Bool := ![[true], [false, true]]

/-- A singular variation graph for `S₀`: `a = false` labelled `A`, `b = true` labelled `B`, edges
`a → a` and `a → b`. -/
def G₂ : StringGraph Bool Bool where
  Adj u _ := u = false
  label u := [u]
  label_ne_nil _ := List.cons_ne_nil _ _

instance : DecidableRel G₂.Adj := fun u _ => inferInstanceAs (Decidable (u = false))

/-- The string paths `[a, b]` and `[a, a, a, b]` of `G₂`. -/
def π₂ : Fin 2 → List Bool := ![[false, true], [false, false, false, true]]

/-- `G₂` with its two vertices swapped: `true` labelled `A`, `false` labelled `B`. -/
def G₃ : StringGraph Bool Bool where
  Adj u _ := u = true
  label u := [!u]
  label_ne_nil _ := List.cons_ne_nil _ _

instance : DecidableRel G₃.Adj := fun u _ => inferInstanceAs (Decidable (u = true))

/-- The string paths of `G₃`. -/
def π₃ : Fin 2 → List Bool := ![[true, false], [true, true, true, false]]

/-- The string `ABBA`. -/
def Sd : Fin 1 → List Bool := ![[false, true, true, false]]

/-- The de Bruijn graph of length `2` of `ABBA`: `0 = AB`, `1 = BB`, `2 = BA`, edges `0 → 1 → 2`. -/
def Gd : StringGraph (Fin 3) Bool where
  Adj u w := (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2)
  label u := ![[false, true], [true, true], [true, false]] u
  label_ne_nil u := by fin_cases u <;> simp

instance : DecidableRel Gd.Adj := fun u w =>
  inferInstanceAs (Decidable ((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2)))

/-- The string path `[0, 1, 2]` of `Gd`. -/
def πd : Fin 1 → List (Fin 3) := ![[0, 1, 2]]

/-- `Gd` with an extra edge `1 → 0` whose labels `BB` and `AB` do not overlap. -/
def Gbad : StringGraph (Fin 3) Bool where
  Adj u w := (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 1 ∧ w = 0)
  label := Gd.label
  label_ne_nil := Gd.label_ne_nil

instance : DecidableRel Gbad.Adj := fun u w =>
  inferInstanceAs (Decidable ((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 1 ∧ w = 0)))

/-- Two vertices with the same label `AB` and no edges. -/
def Gdup : StringGraph (Fin 2) Bool where
  Adj _ _ := False
  label _ := [false, true]
  label_ne_nil _ := List.cons_ne_nil _ _

/-- One vertex labelled `B` and no edges: its only paths are `[()]`. -/
def Gu : StringGraph Unit Bool where
  Adj _ _ := False
  label _ := [true]
  label_ne_nil _ := List.cons_ne_nil _ _

theorem Gu_path {p : List Unit} (hp : Gu.IsPath p) : p = [()] := by
  match p, hp with
  | [], hp => exact absurd rfl hp.1
  | [()], _ => rfl
  | () :: () :: _, hp => exact absurd (List.isChain_cons_cons.mp hp.2).1 id

/-! ### Paths, singular graphs and de Bruijn graphs -/

example : G₁.IsPath [false, true] := by unfold StringGraph.IsPath; decide
example : G₁.IsPath [true] := by unfold StringGraph.IsPath; decide
example : ¬ G₁.IsPath [] := by unfold StringGraph.IsPath; decide
example : ¬ G₁.IsPath [true, false] := by unfold StringGraph.IsPath; decide
example : G₂.IsSingular := by unfold StringGraph.IsSingular; decide
example : ¬ G₁.IsSingular := by unfold StringGraph.IsSingular; decide
example : Gd.IsDeBruijn 2 := ⟨by decide, by decide, by decide⟩
example : ¬ Gd.IsDeBruijn 3 := fun h => absurd (h.label_length 0) (by decide)
example : ¬ Gbad.IsDeBruijn 2 := fun h => absurd (h.adj_overlap 1 0 (by decide)) (by decide)
example : ¬ Gdup.IsDeBruijn 2 := fun h => absurd (h.label_injective (a₁ := 0) (a₂ := 1) rfl)
  (by decide)

/-! ### Labelling extensions and subpath compatibility -/

-- The de Bruijn spelling drops the overlaps; the interval of `[a, b)` is `[a, b + k - 1)`.
example : (dbgExtension Gd 2).spell [0, 1, 2] = [false, true, true, false] := by decide
example : (dbgExtension Gd 2).spell [1] = [true, true] := by decide
example : (dbgExtension Gd 2).spell [] = [] := by decide
example : (dbgExtension Gd 2).interval [0, 1, 2] 1 3 = (1, 4) := by decide
example : (dbgExtension Gd 3).interval [0, 1, 2] 0 1 = (0, 3) := by decide
-- The variation-graph spelling concatenates; `prefixLength` adds the label lengths.
example : (vgExtension G₁).spell [false, true] = [false, false, false, true] := by decide
example : (vgExtension G₁).interval [false, true] 1 2 = (2, 4) := by decide
example : prefixLength G₁ [false, true] 0 = 0 := by decide
example : prefixLength G₁ [true, false, true] 2 = 4 := by decide
example : prefixLength G₁ [false, true] 7 = 4 := by decide
example : letterPositions G₁ [false, true] = [(false, 0), (false, 1), (true, 0), (true, 1)] := by
  decide
example : letterPositions G₂ [] = [] := by decide

/-- An extension whose intervals are empty: not subpath compatible (`c < d` fails). -/
def Lflat : LabelExtension Unit Bool := ⟨fun _ => [], fun _ a _ => (a, a)⟩

/-- An extension whose intervals leave the spelled word: not subpath compatible. -/
def Llong : LabelExtension Unit Bool := ⟨fun _ => [], fun _ a b => (a, b)⟩

example : ¬ Lflat.IsSubpathCompatible Gu := fun h =>
  absurd ((h [()] ⟨by simp, by simp⟩).1 0 1 (by decide) (by decide)).1 (by decide)
example : ¬ Llong.IsSubpathCompatible Gu := fun h =>
  absurd ((h [()] ⟨by simp, by simp⟩).1 0 1 (by decide) (by decide)).2.1 (by decide)
-- On `Gbad` the de Bruijn spelling of the path `[1, 0]` (`BBB`) does not contain `AB`.
example : ¬ (dbgExtension Gbad 2).IsSubpathCompatible Gbad := fun h =>
  absurd ((h [1, 0] ⟨by simp, by decide⟩).1 1 2 (by decide)
    (by decide)).2.2 (by decide)
-- An extension sending `[0, 1)` and `[1, 2)` of `[false, true]` to the same interval.
example : ¬ (⟨fun q => (q.take 1).map fun _ => true, fun _ _ _ => (0, 1)⟩ :
    LabelExtension Bool Bool).IsSubpathCompatible G₁ := fun h =>
  absurd ((h [false, true] ⟨by simp, by decide⟩).2 0 1 1 2 (by decide) (by decide) (by decide)
    (by decide) rfl).1 (by decide)
-- A direct check on the one-vertex graph `Gu`.
example : (vgExtension Gu).IsSubpathCompatible Gu := by
  intro p hp
  obtain rfl := Gu_path hp
  refine ⟨fun a b hab hb => ?_, fun a b a' b' hab hb hab' hb' _ => ?_⟩
  · simp only [List.length_singleton] at hb
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by omega
    decide
  · simp only [List.length_singleton] at hb hb'
    omega
-- The general theorems.
example : (dbgExtension Gd 2).IsSubpathCompatible Gd :=
  dbgExtension_isSubpathCompatible ⟨by decide, by decide, by decide⟩
example : (vgExtension G₁).IsSubpathCompatible G₁ := vgExtension_isSubpathCompatible G₁

/-! ### Representations -/

theorem rep₁ : IsRepresentation G₁ (vgExtension G₁) S₀ π₁ :=
  ⟨fun i => by fin_cases i <;> (unfold StringGraph.IsPath; decide), fun i => by fin_cases i <;> rfl,
    by decide, by decide⟩

theorem rep₂ : IsRepresentation G₂ (vgExtension G₂) S₀ π₂ :=
  ⟨fun i => by fin_cases i <;> (unfold StringGraph.IsPath; decide), fun i => by fin_cases i <;> rfl,
    by decide, by decide⟩

theorem rep₃ : IsRepresentation G₃ (vgExtension G₃) S₀ π₃ :=
  ⟨fun i => by fin_cases i <;> (unfold StringGraph.IsPath; decide), fun i => by fin_cases i <;> rfl,
    by decide, by decide⟩

theorem repd : IsRepresentation Gd (dbgExtension Gd 2) Sd πd :=
  ⟨fun i => by fin_cases i; unfold StringGraph.IsPath; decide, fun i => by fin_cases i; decide,
    by decide, by decide⟩

-- Each condition of a representation can fail alone.
example : ¬ IsRepresentation G₁ (vgExtension G₁) ![[false, true], [false, true]] π₁ := fun h =>
  absurd (h.spell_eq 1) (by decide)
example : ¬ IsRepresentation { G₁ with Adj := fun _ _ => False } (vgExtension G₁) S₀ π₁ :=
  fun h => absurd (h.isPath 1).2 (by simp [π₁])
example : ¬ IsRepresentation Gdup (vgExtension Gdup) ![[false, true]] ![[0]] := fun h => by
  obtain ⟨i, hi⟩ := h.mem_path 1
  fin_cases i
  simp at hi
example : ¬ IsRepresentation { G₁ with Adj := fun _ w => w = true } (vgExtension G₁) S₀ π₁ :=
  fun h => by
    obtain ⟨i, hi⟩ := h.adj_infix true true rfl
    fin_cases i <;> revert hi <;> decide

/-! ### Common `k`-mers and reflection -/

example : IsCommonKmer S₀ 2 0 0 1 2 := by decide
example : IsCommonKmer S₀ 2 1 0 1 1 := by decide
example : IsCommonKmer S₀ 0 0 2 1 0 := by decide
example : ¬ IsCommonKmer S₀ 2 0 0 1 1 := by decide
example : ¬ IsCommonKmer S₀ 2 0 1 1 3 := by decide
example : ¬ IsCommonKmer S₀ 1 1 4 1 4 := by decide
example : ¬ IsCommonKmer S₀ 0 0 3 1 0 := by decide
example : IsCommonKmer S₀ 0 0 2 1 4 := by decide
example : ¬ IsCommonKmer S₀ 0 1 0 0 3 := by decide
-- `AA` at offsets `0` and `1` of `AAAB`: loosely reflected in `G₁` by its whole path `[y, x]`, but
-- not at equal offsets; reflected in `G₂` by `[a, a]` at offsets `0` and `1`.
example : ReflectsLoosely (vgExtension G₁) π₁ 2 1 0 1 1 := by decide
example : ¬ Reflects (vgExtension G₁) π₁ 2 1 0 1 1 := by decide
example : Reflects (vgExtension G₂) π₂ 2 1 0 1 1 := by decide
example : Reflects (vgExtension G₁) π₁ 2 0 0 1 2 := by decide
example : Reflects (vgExtension G₁) π₁ 1 0 1 1 3 := by decide
-- The `1`-mer `A` at `S₀ 0 [0]` and `S₀ 1 [0]`.
example : ¬ ReflectsLoosely (vgExtension G₁) π₁ 1 0 0 1 0 := by decide
example : ReflectsLoosely (vgExtension G₂) π₂ 1 0 0 1 0 := by decide
example : ¬ Reflects (vgExtension G₁) π₁ 1 0 0 1 0 := by decide
-- Empty windows at the end of `AB` and the start of `AAAB` are reflected by no non-empty subpath.
example : ¬ Reflects (vgExtension G₂) π₂ 0 0 2 1 0 := by decide
example : ¬ ReflectsLoosely (vgExtension G₂) π₂ 0 0 2 1 0 := by decide
-- A window longer than the common subpath, and the de Bruijn intervals.
example : ¬ Reflects (vgExtension G₂) π₂ 3 1 0 1 1 := by decide
example : Reflects (dbgExtension Gd 2) πd 2 0 1 0 1 := by decide
example : ¬ Reflects (dbgExtension Gd 2) πd 2 0 1 0 2 := by decide
example : ReflectsLoosely (dbgExtension Gd 2) πd 1 0 1 0 2 := by decide
example : ¬ Reflects (dbgExtension Gd 2) πd 1 0 1 0 2 := by decide
/-- A labelling extension whose interval of `[a, b)` is `[a, b)` on a one-vertex list and
`[a, b + 1)` otherwise. -/
def Lc : LabelExtension Bool Bool :=
  ⟨fun p => p, fun p a b => if p.length = 1 then (a, b) else (a, b + 1)⟩

/-- The string paths `[true]` and `[true, true]`. -/
def πc : Fin 2 → List Bool := ![[true], [true, true]]

-- The common subpath `[true]` of `πc` gets string intervals of different lengths under `Lc`, so
-- each upper bound of `Reflects` and `ReflectsLoosely` matters on its own.
example : ¬ Reflects Lc πc 2 0 0 1 0 := by decide
example : ¬ Reflects Lc πc 2 1 0 0 0 := by decide
example : ¬ ReflectsLoosely Lc πc 2 1 0 0 0 := by decide
example : Reflects Lc πc 1 0 0 1 0 := by decide
example : ReflectsLoosely (vgExtension G₂) π₂ 2 1 0 1 1 :=
  (show Reflects (vgExtension G₂) π₂ 2 1 0 1 1 by decide).loosely

/-! ### `k`-completeness -/

example : IsLooselyKComplete (vgExtension G₁) S₀ π₁ 2 := by decide
example : ¬ IsKComplete (vgExtension G₁) S₀ π₁ 2 := by decide
example : ¬ IsKComplete (vgExtension G₁) S₀ π₁ 1 := by decide
example : ¬ IsLooselyKComplete (vgExtension G₁) S₀ π₁ 1 := by decide
example : IsKComplete (vgExtension G₂) S₀ π₂ 1 := by decide
example : IsKComplete (vgExtension G₂) S₀ π₂ 2 := by decide
example : IsKComplete (vgExtension G₃) S₀ π₃ 2 := by decide
example : IsKComplete (dbgExtension Gd 2) Sd πd 2 := by decide
-- `k = 0` is never complete for a non-empty family (`pos_of_isKComplete`).
example : ¬ IsKComplete (vgExtension G₂) S₀ π₂ 0 := by decide
example : ¬ IsKComplete (vgExtension G₂) S₀ π₂ 0 := fun h => by
  have := pos_of_isKComplete rep₂ h 0
  omega
example : IsLooselyKComplete (vgExtension G₂) S₀ π₂ 2 := (by decide : IsKComplete _ _ _ 2).loosely

/-! ### Extendability and `k`-faithfulness -/

example : DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 0) (1, 1) := by decide
example : DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 2) (0, 0) := by decide
example : ¬ DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 0) (1, 2) := by decide
example : ¬ DirectlyExtendable (vgExtension G₂) π₂ 2 (0, 0) (1, 0) := by decide
example : DirectlyExtendable (vgExtension G₂) π₂ 1 (0, 0) (1, 0) := by decide
example : ¬ DirectlyExtendable (vgExtension G₂) π₂ 2 (0, 0) (0, 1) := by decide
example : DirectlyExtendable (vgExtension G₁) π₁ 2 (0, 0) (1, 1) := by decide
example : ¬ DirectlyExtendable (vgExtension G₁) π₁ 3 (0, 0) (1, 1) := by decide
example : DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 1) (1, 2) := by decide
example : DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 0) (1, 1) =
    DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 0) (1, 1) := rfl
example : (show DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 0) (1, 1) by decide).symm =
    (by decide : DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 1) (1, 0)) := rfl
example : (π₂ 1)[0]? = (π₂ 1)[1]? :=
  (show DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 0) (1, 1) by decide).getElem?_eq
-- `(0, 0)` reaches `(1, 1)` through `(1, 2)`, and every position reaches itself.
example : Extendable (vgExtension G₂) π₂ 2 (0, 0) (1, 1) :=
  .head (b := (1, 2)) (by decide) (.single (by decide))
example : Extendable (vgExtension G₂) π₂ 3 (0, 0) (0, 0) := .refl
example : (π₂ 0)[0]? = (π₂ 1)[1]? :=
  Extendable.getElem?_eq (.head (b := (1, 2)) (by decide) (.single (by decide)) :
    Extendable (vgExtension G₂) π₂ 2 (0, 0) (1, 1))

theorem extendable_eq_of_isolated {L : LabelExtension Bool Bool} {π : Fin 2 → List Bool} {k : ℕ}
    {o : Fin 2 × ℕ} (h : ∀ o', DirectlyExtendable L π k o o' → o' = o) {o' : Fin 2 × ℕ}
    (he : Extendable L π k o o') : o' = o := by
  induction he with
  | refl => rfl
  | tail _ hbc ih => subst ih; exact h _ hbc

/-- At `k = 3`, every position to which the occurrence `(0, 0)` of `a` in `[a, b]` is directly
`3`-extendable is `(0, 0)` itself. -/
theorem isolated₂ : ∀ o', DirectlyExtendable (vgExtension G₂) π₂ 3 (0, 0) o' → o' = (0, 0) := by
  rintro ⟨i', j'⟩ h
  have hb : j' < (π₂ i').length := by
    obtain ⟨m, m', -, -, -, h4, -⟩ := h
    simpa using (show j' + m' < (π₂ i').length from h4).trans_le' (Nat.le_add_right _ _)
  fin_cases i' <;> simp [π₂] at hb <;> interval_cases j' <;>
    first | rfl | exact absurd h (by decide)

example : ¬ Extendable (vgExtension G₂) π₂ 3 (0, 0) (1, 0) := fun h =>
  absurd (extendable_eq_of_isolated isolated₂ h) (by decide)
example : ¬ IsKFaithful (vgExtension G₂) π₂ 3 := fun h =>
  absurd (extendable_eq_of_isolated isolated₂ (h false 0 0 1 0 rfl rfl)) (by decide)

/-- Symmetry of `k`-extendability, proved here again. -/
theorem extendable_symm' {L : LabelExtension Bool Bool} {π : Fin 2 → List Bool} {k : ℕ}
    {o o' : Fin 2 × ℕ} (h : Extendable L π k o o') : Extendable L π k o' o := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨m, m', h1, h2, h3, h4, h5, h6⟩ := hbc
    exact Relation.ReflTransGen.head ⟨m, m', h2, h1, h4, h3, h5.symm, h5 ▸ h6⟩ ih

/-- The hub criterion, proved here again so that the checks below do not depend on the module's
proofs. -/
theorem isKFaithful_of_hub' {L : LabelExtension Bool Bool} {π : Fin 2 → List Bool} {k : ℕ}
    (hub : Bool → Fin 2 × ℕ)
    (h : ∀ (v : Bool) (i : Fin 2) (j : ℕ), (π i)[j]? = some v → Extendable L π k (i, j) (hub v)) :
    IsKFaithful L π k :=
  fun v i j i' j' h1 h2 => (h v i j h1).trans (extendable_symm' (h v i' j' h2))

example : IsKFaithful (vgExtension G₂) π₂ 2 := by
  refine isKFaithful_of_hub (fun v => if v then (1, 3) else (1, 1)) ?_
  intro v i j h
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  fin_cases i
  · have hj2 : j < 2 := by simpa [π₂] using hj
    interval_cases j
    · exact .head (show DirectlyExtendable (vgExtension G₂) π₂ 2 (0, 0) (1, 2) by decide)
        (.single (show DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 2) (1, 1) by decide))
    · exact .single (show DirectlyExtendable (vgExtension G₂) π₂ 2 (0, 1) (1, 3) by decide)
  · have hj2 : j < 4 := by simpa [π₂] using hj
    interval_cases j
    · exact .single (show DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 0) (1, 1) by decide)
    · exact .refl
    · exact .single (show DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 2) (1, 1) by decide)
    · exact .refl

theorem faithful₂ : IsKFaithful (vgExtension G₂) π₂ 2 := by
  refine isKFaithful_of_hub' (fun v => if v then (1, 3) else (1, 1)) ?_
  intro v i j h
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  fin_cases i
  · have hj2 : j < 2 := by simpa [π₂] using hj
    interval_cases j
    · exact .head (show DirectlyExtendable (vgExtension G₂) π₂ 2 (0, 0) (1, 2) by decide)
        (.single (show DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 2) (1, 1) by decide))
    · exact .single (show DirectlyExtendable (vgExtension G₂) π₂ 2 (0, 1) (1, 3) by decide)
  · have hj2 : j < 4 := by simpa [π₂] using hj
    interval_cases j
    · exact .single (show DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 0) (1, 1) by decide)
    · exact .refl
    · exact .single (show DirectlyExtendable (vgExtension G₂) π₂ 2 (1, 2) (1, 1) by decide)
    · exact .refl

theorem faithful₃ : IsKFaithful (vgExtension G₃) π₃ 2 := by
  refine isKFaithful_of_hub' (fun v => if v then (1, 1) else (1, 3)) ?_
  intro v i j h
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  fin_cases i
  · have hj2 : j < 2 := by simpa [π₃] using hj
    interval_cases j
    · exact .head (show DirectlyExtendable (vgExtension G₃) π₃ 2 (0, 0) (1, 2) by decide)
        (.single (show DirectlyExtendable (vgExtension G₃) π₃ 2 (1, 2) (1, 1) by decide))
    · exact .single (show DirectlyExtendable (vgExtension G₃) π₃ 2 (0, 1) (1, 3) by decide)
  · have hj2 : j < 4 := by simpa [π₃] using hj
    interval_cases j
    · exact .single (show DirectlyExtendable (vgExtension G₃) π₃ 2 (1, 0) (1, 1) by decide)
    · exact .refl
    · exact .single (show DirectlyExtendable (vgExtension G₃) π₃ 2 (1, 2) (1, 1) by decide)
    · exact .refl

example : IsKFaithful (dbgExtension Gd 2) πd 2 := isKFaithful_dbg ⟨by decide, by decide, by decide⟩
example : Extendable (vgExtension G₂) π₂ 2 (1, 1) (0, 0) :=
  Extendable.symm (.head (b := (1, 2)) (by decide) (.single (by decide)))

/-! ### Equivalence -/

-- `G₁` and `G₂` disagree on the `1`-mer `A` at the starts of `AB` and `AAAB`.
example : ¬ LooselyEquivalent (vgExtension G₁) π₁ (vgExtension G₂) π₂ S₀ := fun h =>
  absurd ((h 1 (by decide) 0 0 1 0 (by decide)).mpr (by decide)) (by decide)
example : ¬ Equivalent (vgExtension G₁) π₁ (vgExtension G₂) π₂ S₀ := fun h =>
  absurd ((h 1 (by decide) 0 0 1 0 (by decide)).mpr (by decide)) (by decide)

theorem equivalent_of_bounded {V V' : Type} {L : LabelExtension V Bool} {π : Fin 2 → List V}
    {L' : LabelExtension V' Bool} {π' : Fin 2 → List V'} {S : Fin 2 → List Bool} (N : ℕ)
    (hN : ∀ i, (S i).length < N)
    (h : ∀ m < N, 0 < m → ∀ i, ∀ p < N, ∀ i', ∀ p' < N, IsCommonKmer S m i p i' p' →
      (Reflects L π m i p i' p' ↔ Reflects L' π' m i p i' p')) :
    Equivalent L π L' π' S := by
  intro m hm i p i' p' hc
  have := hc.1
  have := hc.2.1
  have := hN i
  have := hN i'
  exact h m (by omega) hm i p (by omega) i' p' (by omega) hc

set_option synthInstance.maxSize 4096 in
/-- `G₂` and its relabelling `G₃` are equivalent, checked over every window. -/
theorem equiv₂₃ : Equivalent (vgExtension G₂) π₂ (vgExtension G₃) π₃ S₀ :=
  equivalent_of_bounded 5 (by decide) (by decide)

-- Every representation is equivalent, and loosely equivalent, to itself; `G₁` is not loosely
-- equivalent to itself read with aligned reflection on one side: the two readings differ on the
-- window pair `AA`, `AA` of `AAAB`.
example : Equivalent (vgExtension G₁) π₁ (vgExtension G₁) π₁ S₀ := fun _ _ _ _ _ _ _ => Iff.rfl
example : LooselyEquivalent (vgExtension G₁) π₁ (vgExtension G₁) π₁ S₀ :=
  fun _ _ _ _ _ _ _ => Iff.rfl
example : ¬ ∀ m, 0 < m → ∀ i p i' p', IsCommonKmer S₀ m i p i' p' →
    (Reflects (vgExtension G₁) π₁ m i p i' p' ↔ ReflectsLoosely (vgExtension G₁) π₁ m i p i' p') :=
  fun h => absurd ((h 2 (by decide) 1 0 1 1 (by decide)).mpr (by decide)) (by decide)
-- Two representations of `{A, A}` that differ only on the `1`-mer `A`: one vertex `a` on both
-- string paths, or one vertex `A` per string.
example : ¬ Equivalent (vgExtension G₂) ![[false], [false]]
    (vgExtension (⟨⟨fun _ _ => False⟩, fun _ => [false], fun _ => List.cons_ne_nil _ _⟩ :
      StringGraph (Fin 2) Bool)) ![[0], [1]] ![[false], [false]] :=
  fun h => absurd ((h 1 (by decide) 0 0 1 0 (by decide)).mp (by decide)) (by decide)

example : Equivalent (vgExtension G₂) π₂ (vgExtension G₃) π₃ S₀ :=
  equivalent_of_complete_faithful rep₂ rep₃ (by decide) (by decide) faithful₂ faithful₃

/-! ### Letter positions, merged positions and `k`-linked positions -/

example : letterPositions G₁ (true :: [false]) =
    (List.range 2).map (Prod.mk true) ++ letterPositions G₁ [false] := letterPositions_cons G₁ _ _
example : (letterPositions G₁ [false, true, true]).length = 6 := by
  rw [length_letterPositions]; decide
example : [false, true] ≠ [true, false] := fun h =>
  absurd (congrArg (letterPositions G₂) h) (by decide)
example (p q : List Bool) (h : letterPositions G₁ p = letterPositions G₁ q) : p = q :=
  letterPositions_injective G₁ h

theorem merged_iff_getElem? {V : Type} (G : StringGraph V Bool) (π : Fin 2 → List V)
    (a b : Fin 2 × ℕ) :
    Merged G π a b ↔ (letterPositions G (π a.1))[a.2]? ≠ none ∧
      (letterPositions G (π a.1))[a.2]? = (letterPositions G (π b.1))[b.2]? := by
  constructor
  · rintro ⟨e, h1, h2⟩
    exact ⟨by simp [h1], h1.trans h2.symm⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp h1
    exact ⟨e, he, h2 ▸ he⟩

-- In `G₂` the four letters `A` are spelled by `a`. In `G₁` the letters spelled by `x` are merged
-- across `AB` and `AAAB`, but the two `A`s of `y` sit at different offsets of its label and are
-- not merged, nor is either merged with the `A` of `x`.
example : Merged G₂ π₂ (0, 0) (1, 2) := (merged_iff_getElem? _ _ _ _).mpr (by decide)
example : Merged G₂ π₂ (0, 0) (1, 0) := (merged_iff_getElem? _ _ _ _).mpr (by decide)
example : ¬ Merged G₂ π₂ (0, 0) (0, 1) := fun h => absurd ((merged_iff_getElem? _ _ _ _).mp h)
  (by decide)
example : ¬ Merged G₁ π₁ (0, 0) (1, 0) := fun h => absurd ((merged_iff_getElem? _ _ _ _).mp h)
  (by decide)
example : ¬ Merged G₁ π₁ (1, 0) (1, 1) := fun h => absurd ((merged_iff_getElem? _ _ _ _).mp h)
  (by decide)
example : Merged G₁ π₁ (0, 1) (1, 3) := (merged_iff_getElem? _ _ _ _).mpr (by decide)
example : Merged G₁ π₁ (0, 0) (1, 2) := (merged_iff_getElem? _ _ _ _).mpr (by decide)
example : ¬ Merged G₂ π₂ (0, 2) (0, 2) := fun h => absurd ((merged_iff_getElem? _ _ _ _).mp h)
  (by decide)

theorem kmerLinked_iff (S : Fin 2 → List Bool) (k : ℕ) (a b : Fin 2 × ℕ) :
    KmerLinked S k a b ↔
      ∃ t < k, t ≤ a.2 ∧ t ≤ b.2 ∧ IsCommonKmer S k a.1 (a.2 - t) b.1 (b.2 - t) := by
  constructor
  · rintro ⟨p, p', t, ht, hc, ha, hb⟩
    refine ⟨t, ht, by omega, by omega, ?_⟩
    rwa [show a.2 - t = p by omega, show b.2 - t = p' by omega]
  · rintro ⟨t, ht, h1, h2, hc⟩
    exact ⟨a.2 - t, b.2 - t, t, ht, hc, by omega, by omega⟩

example : KmerLinked S₀ 2 (1, 1) (1, 2) := ⟨0, 1, 1, by decide, by decide, rfl, rfl⟩
example : KmerLinked S₀ 2 (0, 1) (1, 3) := (kmerLinked_iff _ _ _ _).mpr (by decide)
example : ¬ KmerLinked S₀ 2 (0, 0) (1, 0) := fun h => absurd ((kmerLinked_iff _ _ _ _).mp h)
  (by decide)
example : ¬ KmerLinked S₀ 2 (1, 0) (1, 3) := fun h => absurd ((kmerLinked_iff _ _ _ _).mp h)
  (by decide)
example : ¬ KmerLinked S₀ 0 (0, 0) (0, 0) := fun h => absurd ((kmerLinked_iff _ _ _ _).mp h)
  (by decide)
example : ¬ KmerLinked S₀ 3 (1, 0) (1, 1) := fun h => absurd ((kmerLinked_iff _ _ _ _).mp h)
  (by decide)

-- The general results, instantiated on `G₂` (`k = 2`).
example : (letterPositions G₂ (π₂ 1)).extract 0 2 = (letterPositions G₂ (π₂ 1)).extract 1 3 :=
  (reflects_vgExtension_iff G₂ π₂ (m := 2) (by decide) 1 0 1 1 (by decide) (by decide)).mp
    (by decide)
example : Merged G₂ π₂ (1, 1) (1, 2) :=
  merged_of_kmerLinked (k := 2) rep₂ (by decide) ⟨0, 1, 1, by decide, by decide, rfl, rfl⟩
example : Relation.ReflTransGen (KmerLinked S₀ 2) (0, 0) (1, 0) :=
  reflTransGen_kmerLinked_of_merged rep₂ (by decide) faithful₂
    ((merged_iff_getElem? _ _ _ _).mpr (by decide))
example : Relation.ReflTransGen (KmerLinked S₀ 2) (0, 0) (1, 1) :=
  reflTransGen_kmerLinked_of_extendable (o := (0, 0)) (o' := (1, 1)) rep₂ (by decide)
    (.head (b := (1, 2)) (by decide) (.single (by decide))) (v := false) rfl (t := 0) (by decide)
example : Merged G₂ π₂ (0, 0) (1, 1) ↔ Merged G₃ π₃ (0, 0) (1, 1) :=
  merged_iff_of_complete_faithful rep₂ rep₃ (by decide) (by decide) faithful₂ faithful₃ _ _
example : 0 < 2 := pos_of_isKComplete rep₃ (by decide) 1

/-! ### Overlapping intervals and the lemma of Section 2.4 -/

example : Overlaps (0, 2) (1, 3) := ⟨1, by decide, by decide, by decide, by decide⟩
example : ¬ Overlaps (0, 2) (2, 4) := fun ⟨y, h1, h2, h3, h4⟩ => by simp at *; omega
example : ¬ Overlaps (1, 1) (0, 4) := fun ⟨y, h1, h2, h3, h4⟩ => by simp at *; omega
example : ∃ j₂', (π₃ 1)[j₂']? = some true ∧
    Overlaps ((vgExtension G₃).interval (π₃ 1) j₂' (j₂' + 1))
      ((vgExtension G₂).interval (π₂ 1) 1 (1 + 1)) :=
  exists_overlaps_of_extendable (k := 2) (i₁ := 0) (i₂ := 1) (j₂ := 1) rep₂ rep₃ (by decide)
    (v := false) (j₁ := 0) rfl
    (.head (b := (1, 2)) (by decide) (.single (by decide))) (j₁' := 0) rfl
    ⟨0, by decide, by decide, by decide, by decide⟩

/-! ### The merged variation graph -/

example : (mergedGraph S₀ 2).IsSingular := isSingular_mergedGraph S₀ 2
example : mergedLetter S₀ 2 (mergedMk S₀ 2 ⟨(1, 3), by decide⟩) = true := rfl
example : (mergedGraph S₀ 2).label (mergedMk S₀ 2 ⟨(1, 0), by decide⟩) = [false] := rfl
example : (S₀ 0)[0] = (S₀ 1)[2] :=
  getElem_eq_of_kmerLinked S₀ 2 (a := ⟨(0, 0), by decide⟩) (b := ⟨(1, 2), by decide⟩)
    ⟨0, 2, 0, by decide, by decide, rfl, rfl⟩
-- The four letters `A` of `S₀` form one class: `AB` links `(0, 0)` to `(1, 2)`, and `AA` links
-- `(1, 2)` to `(1, 1)` and `(1, 1)` to `(1, 0)`.
example : mergedMk S₀ 2 ⟨(0, 0), by decide⟩ = mergedMk S₀ 2 ⟨(1, 0), by decide⟩ := by
  have e1 : mergedMk S₀ 2 ⟨(0, 0), by decide⟩ = mergedMk S₀ 2 ⟨(1, 2), by decide⟩ :=
    Quot.sound ⟨0, 2, 0, by decide, by decide, rfl, rfl⟩
  have e2 : mergedMk S₀ 2 ⟨(1, 2), by decide⟩ = mergedMk S₀ 2 ⟨(1, 1), by decide⟩ :=
    Quot.sound ⟨1, 0, 1, by decide, by decide, rfl, rfl⟩
  have e3 : mergedMk S₀ 2 ⟨(1, 1), by decide⟩ = mergedMk S₀ 2 ⟨(1, 0), by decide⟩ :=
    Quot.sound ⟨1, 0, 0, by decide, by decide, rfl, rfl⟩
  exact e1.trans (e2.trans e3)
example : (vgExtension (mergedGraph S₀ 2)).spell (mergedPaths S₀ 2 1) = S₀ 1 := by decide
example : (vgExtension (mergedGraph S₀ 2)).spell (mergedPaths S₀ 2 0) = S₀ 0 := by decide
example : (mergedPaths S₀ 2 1).length = 4 := by decide
example : (mergedPaths S₀ 2 1)[2]'(by decide) = mergedMk S₀ 2 ⟨(1, 2), by decide⟩ := rfl
example : (mergedGraph S₀ 2).Adj (mergedMk S₀ 2 ⟨(1, 0), by decide⟩)
    (mergedMk S₀ 2 ⟨(1, 1), by decide⟩) := ⟨1, 0, by decide, rfl, rfl⟩
example : (mergedGraph S₀ 2).Adj (mergedMk S₀ 2 ⟨(1, 2), by decide⟩)
    (mergedMk S₀ 2 ⟨(1, 3), by decide⟩) := ⟨1, 2, by decide, rfl, rfl⟩
-- No edge leaves the class of a final letter `B`.
example (w : MergedVertex S₀ 2) :
    ¬ (mergedGraph S₀ 2).Adj (mergedMk S₀ 2 ⟨(0, 1), by decide⟩) w := by
  rintro ⟨i, x, hx, h1, -⟩
  have h := congrArg (mergedLetter S₀ 2) h1
  change (S₀ 0)[1] = (S₀ i)[x] at h
  have key : ∀ i : Fin 2, ∀ x < 4, ∀ _ : x + 1 < (S₀ i).length, (S₀ i)[x]? ≠ some true := by
    decide
  have hx4 : x < 4 := by fin_cases i <;> simp [S₀] at hx <;> omega
  exact key i x hx4 hx (by rw [List.getElem?_eq_getElem (by omega), ← h]; rfl)
-- On the single string `AB` at `2`, the class of `A` has no edge to itself.
example : ¬ (mergedGraph ![[false, true]] 2).Adj (mergedMk ![[false, true]] 2 ⟨(0, 0), by decide⟩)
    (mergedMk ![[false, true]] 2 ⟨(0, 0), by decide⟩) := by
  rintro ⟨i, x, hx, h1, h2⟩
  fin_cases i
  obtain rfl : x = 0 := by simp at hx; omega
  exact Bool.false_ne_true (congrArg (mergedLetter ![[false, true]] 2) h2)
example : IsRepresentation (mergedGraph S₀ 2) (vgExtension (mergedGraph S₀ 2)) S₀
    (mergedPaths S₀ 2) := isRepresentation_mergedGraph S₀ 2 (by decide)
example : IsKComplete (vgExtension (mergedGraph S₀ 2)) S₀ (mergedPaths S₀ 2) 2 :=
  isKComplete_mergedGraph S₀ 2 (by decide)
example : IsKFaithful (vgExtension (mergedGraph S₀ 2)) (mergedPaths S₀ 2) 2 :=
  isKFaithful_mergedGraph S₀ 2
example : Equivalent (vgExtension G₂) π₂ (vgExtension (mergedGraph S₀ 2)) (mergedPaths S₀ 2) S₀ :=
  (vg_exists_unique S₀ 2 (by decide) (by decide)).2 G₂ π₂ rep₂ (by decide) faithful₂

/-! ### The de Bruijn graph of `ABBA` -/

example : ((dbgPaths Sd 2 0).map (dbgGraph Sd 2 (by decide)).label) =
    [[false, true], [true, true], [true, false]] := by decide
example : (dbgPaths Sd 3 0).length = 2 := by decide
-- Every vertex is a whole window: none is a shorter word at the end of `ABBA`.
example (v : DbgVertex Sd 2) : v.1.length = 2 := by
  obtain ⟨w, i, p, hp, rfl⟩ := v
  fin_cases i
  simp [Sd] at hp
  interval_cases p <;> rfl
example : (dbgExtension (dbgGraph Sd 2 (by decide)) 2).spell (dbgPaths Sd 2 0) = Sd 0 := by
  decide
example : (dbgGraph Sd 2 (by decide)).Adj ⟨[false, true], 0, 0, by decide, rfl⟩
    ⟨[true, true], 0, 1, by decide, rfl⟩ := ⟨0, 0, by decide, rfl, rfl⟩
example : ¬ (dbgGraph Sd 2 (by decide)).Adj ⟨[true, true], 0, 1, by decide, rfl⟩
    ⟨[false, true], 0, 0, by decide, rfl⟩ := by
  rintro ⟨i, p, hp, h1, h2⟩
  fin_cases i
  simp [Sd] at hp
  interval_cases p <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
example : ¬ (dbgGraph Sd 2 (by decide)).Adj ⟨[false, true], 0, 0, by decide, rfl⟩
    ⟨[true, false], 0, 2, by decide, rfl⟩ := by
  rintro ⟨i, p, hp, h1, h2⟩
  fin_cases i
  simp [Sd] at hp
  interval_cases p <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
example : (dbgGraph Sd 2 (by decide)).IsDeBruijn 2 := isDeBruijn_dbgGraph Sd 2 (by decide)
example : IsRepresentation (dbgGraph Sd 2 (by decide)) (dbgExtension (dbgGraph Sd 2 (by decide)) 2)
    Sd (dbgPaths Sd 2) := isRepresentation_dbgGraph Sd 2 (by decide) (by decide)
example : IsKComplete (dbgExtension (dbgGraph Sd 2 (by decide)) 2) Sd (dbgPaths Sd 2) 2 :=
  isKComplete_dbg (isDeBruijn_dbgGraph Sd 2 (by decide))
    (isRepresentation_dbgGraph Sd 2 (by decide) (by decide))
-- The hand-built `Gd` and the constructed graph are isomorphic.
example : ∃ e : Fin 3 ≃ DbgVertex Sd 2,
    (∀ v, (dbgGraph Sd 2 (by decide)).label (e v) = Gd.label v) ∧
    (∀ v w, (dbgGraph Sd 2 (by decide)).Adj (e v) (e w) ↔ Gd.Adj v w) ∧
    ∀ i, dbgPaths Sd 2 i = (πd i).map e :=
  dbg_unique ⟨by decide, by decide, by decide⟩ (isDeBruijn_dbgGraph Sd 2 (by decide)) repd
    (isRepresentation_dbgGraph Sd 2 (by decide) (by decide))

/-! ### The literal reading of the source fails -/

example := not_looselyEquivalent_counterexample

end Cslib.Bioinformatics.Assembly.PangenomeRepresentation
