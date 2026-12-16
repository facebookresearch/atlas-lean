/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NurikabeDefs

namespace MetaMathlibExt.Complexity.NPComplete.Nurikabe

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NurikabeInstance) :
    nurikabeDec (bitEncode i) = true ↔ WellFormed i ∧ NurikabeFeasible i := by
  simp [nurikabeDec, bitDecode_bitEncode]

/-- A grid with one row and one column has one cell. -/
private theorem cell_eq {i : NurikabeInstance} (hr : rows i = 1) (hc : cols i = 1)
    (x y : Fin (rows i) × Fin (cols i)) : x = y :=
  Prod.ext (Fin.ext (by have := x.1.isLt; have := y.1.isLt; omega))
    (Fin.ext (by have := x.2.isLt; have := y.2.isLt; omega))

/-- In a graph on one vertex `v`, every connected component is `{v}`. -/
private theorem supp_eq {V : Type*} {G : SimpleGraph V} (hV : ∀ a b : V, a = b)
    (C : G.ConnectedComponent) (v : V) : C.supp = {v} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun w _ => hV w v⟩
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h w => rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hV v w]

/-- The white area of the all-white `1 × 1` grid holding `k` is its one cell. -/
private theorem one_cell_solves : Solves ([[1]] : NurikabeInstance) fun _ _ => false := by
  have e := cell_eq (i := [[1]]) rfl rfl
  refine ⟨fun _ _ => rfl, fun C => ?_, fun a => absurd a.2 (by simp), fun r c hr => ?_⟩
  · let v : {x : Fin (rows [[1]]) × Fin (cols [[1]]) | (fun _ _ => false) x.1 x.2 = false} :=
      ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩
    have hs := supp_eq (fun a b => Subtype.ext (e a.1 b.1)) C v
    refine ⟨v, by rw [hs]; rfl, show (1 : ℕ) ≠ 0 by decide, fun w _ _ => Subtype.ext (e w.1 v.1),
      ?_⟩
    rw [hs, Set.ncard_singleton]
    rfl
  · exact absurd hr (by simp [rows])

/-- With the number `2` the white area of the one cell has one cell, not two. -/
private theorem two_not_feasible : ¬ NurikabeFeasible ([[2]] : NurikabeInstance) := by
  rintro ⟨p, h1, h2, -, -⟩
  have e := cell_eq (i := [[2]]) rfl rfl
  have hw : p 0 0 = false := h1 (⟨0, by decide⟩, ⟨0, by decide⟩) (by decide)
  let v : {x : Fin (rows [[2]]) × Fin (cols [[2]]) | p x.1 x.2 = false} :=
    ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), hw⟩
  obtain ⟨u, -, -, -, hcard⟩ := h2 (SimpleGraph.connectedComponentMk _ v)
  rw [supp_eq (fun a b => Subtype.ext (e a.1 b.1)) _ v, Set.ncard_singleton,
    show u = v from Subtype.ext (e u.1 v.1)] at hcard
  exact absurd hcard (show ¬ (1 : ℕ) = 2 by decide)

/-- The decision problem accepts the `1 × 1` grid holding `1`. -/
example : nurikabeDec (bitEncode ([[1]] : NurikabeInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed rows cols; decide, _, one_cell_solves⟩

/-- It rejects the `1 × 1` grid holding `2`, a well-formed instance. -/
example : WellFormed ([[2]] : NurikabeInstance) ∧
    nurikabeDec (bitEncode ([[2]] : NurikabeInstance)) = false :=
  ⟨by unfold WellFormed rows cols; decide, by
    simp [nurikabeDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects the empty grid: with no cell every rule holds, and only the requirement of a row
rejects it. -/
example : NurikabeFeasible ([] : NurikabeInstance) ∧
    nurikabeDec (bitEncode ([] : NurikabeInstance)) = false := by
  have hw : ¬ WellFormed ([] : NurikabeInstance) := fun h => absurd h.1 (by decide)
  refine ⟨⟨fun _ _ => false, fun x => x.1.elim0, fun C => ?_, fun a => a.1.1.elim0,
    fun r c hr => absurd hr (by simp [rows])⟩, by simp [nurikabeDec, bitDecode_bitEncode, hw]⟩
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h w => exact w.1.1.elim0

/-- A lone continuation bit is a truncated instance encoding. -/
example : nurikabeDec [true] = false := by
  have h : bitDecode (α := NurikabeInstance) [true] = none := rfl
  simp [nurikabeDec, h]

end MetaMathlibExt.Complexity.NPComplete.Nurikabe
