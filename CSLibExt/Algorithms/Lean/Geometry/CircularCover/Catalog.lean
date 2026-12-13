/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Gap

/-!
# An input-indexed cover, an uncovered cell, or a malformed arc

The array position is the arc ID, so duplicate geometry need not have the same toll. A
valid but incomplete catalog returns a nonempty open interval missed by every arc. A
malformed catalog instead gives an offending original ID. The two failures are different.
-/

public section
namespace Cslib.Algorithms.Lean.CircularCover
open Finset

/-- **Three distinct outcomes for an input array.** Successful purchases refer to its
original positions. The open-cell result certifies missing continuum coverage.

Source: constructive result interface for the deterministic solver here. -/
inductive Result (n : ℕ) where
  /-- **An original entry with invalid coordinates.**

Source: input-domain check here. -/
  | invalid (id : Fin n)
  /-- **Two rational boundaries enclosing a genuine uncovered open interval.**

Source: open-cell failure certificate here. -/
  | uncovered (left right : ℚ)
  /-- **Exact purchase cost and the distinct bought IDs.**

Source: attaining-cover representation here. -/
  | bought (amount : ℚ≥0) (ids : Finset (Fin n))
  deriving DecidableEq

/-- **Solve the indexed catalog, returning evidence in all cases.** The input uses one
`(arc,toll)` pair per array entry. A rejected valid catalog never reports merely a failed
search branch: it identifies an interval outside every supplied arc.

Source: assembled here from the anchored solver and the independent gap checker. -/
def catalog (items : Array (Arc × ℚ≥0)) : Result items.size :=
  let A := fun i : Fin items.size => items[i.val].1
  let w := fun i : Fin items.size => items[i.val].2
  match (List.finRange items.size).find? (fun i => !(A i).valid) with
  | some i => .invalid i
  | none => match solve A w with
    | some (v,S) => .bought v S
    | none => let g := (gap A univ).getD (0,0); .uncovered g.1 g.2

/-- **The answer on original IDs has the advertised meaning.** An invalid ID fails the
coordinate check. An uncovered cell is nonempty and its whole open image misses every
arc. A purchase set covers the real circle, pays precisely its own sum, and attains the
least sum over all subfamilies of those same input indices.

Source: total certificate theorem proved here for the finite indexed catalog. -/
theorem catalog_spec (items : Array (Arc × ℚ≥0)) :
    let A := fun i : Fin items.size => items[i.val].1
    let w := fun i : Fin items.size => items[i.val].2
    match catalog items with
    | .invalid i => (A i).valid = false
    | .uncovered u v => (∀ i, (A i).valid = true) ∧ 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
        ∀ x : ℝ, (u : ℝ) < x → x < (v : ℝ) → ∀ i, (x : AddCircle (1:ℝ)) ∉ (A i).region
    | .bought v S => (∀ i, (A i).valid = true) ∧ Covers A S ∧ price w S = v ∧
        IsLeast {t | ∃ F, Covers A F ∧ price w F = t} v := by
  let A := fun i : Fin items.size => items[i.val].1
  let w := fun i : Fin items.size => items[i.val].2
  unfold catalog; dsimp only
  cases bad : (List.finRange items.size).find? (fun i => !(A i).valid) with
  | some i => have failed := List.find?_some bad; simpa using failed
  | none =>
    have valid (i : Fin items.size) : (A i).valid = true := by
      have no := List.find?_eq_none.mp bad i (List.mem_finRange i); simpa using no
    obtain ⟨accept,spec⟩ := solve_spec A w
    cases ret : solve A w with
    | some pair => obtain ⟨v,S⟩ := pair; exact ⟨valid,spec _ _ ret⟩
    | none =>
      cases miss : gap A univ with
      | none =>
        have covered := (gap_spec A univ).1.mp miss
        have pass := accept.mpr ⟨valid,covered⟩; rw [ret] at pass; cases pass
      | some pair =>
        obtain ⟨u,v⟩ := pair; obtain ⟨lo,lt,hi,openCell⟩ := (gap_spec A univ).2 u v miss
        exact ⟨valid,lo,lt,hi,fun x a b i => openCell x a b i (mem_univ _)⟩

end Cslib.Algorithms.Lean.CircularCover
