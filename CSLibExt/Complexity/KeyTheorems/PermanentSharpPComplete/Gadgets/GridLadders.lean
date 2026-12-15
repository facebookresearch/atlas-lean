/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridMatrix
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Ladder

/-!
# The ladders of the grid matrix

Each literal cell carries two ladders, realising the two edges of weight `-1` of its exclusive-or
gadget. This file checks the ladder specification for each of them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

variable {R : Type*} [CommRing R]

/-- **The grid matrix.** For a dense CNF formula $\varphi$ and $m, V, k \in \mathbb{N}$, the
zero-one matrix over a commutative ring, indexed by the grid vertices $(r, s, o)$, whose entry
from $x$ to $y$ is $1$ when the grid matrix on structured vertices has entry true from $x$ to $y$,
and $0$ otherwise. -/
def gridMat (φ : CNF) (m V k : ℕ) : Matrix (Vtx m V k) (Vtx m V k) R :=
  Matrix.of fun x y => if vadj φ m V k x y then 1 else 0

-- The vertices of a ladder. For `o = ((r, s), e)` with $e \in \{0, 1\}$: when cell
-- $(r, s)$ holds a literal, vertex `(r, s, inr (2 e, j))` is labelled `some (j, false)` (vertex
-- $a_j$ of the ladder) and vertex `(r, s, inr (2 e + 1, j))` is labelled `some (j, true)` (vertex
-- $b_j$); every other vertex is labelled `none`.
def gridLv (φ : CNF) {m V k : ℕ} (o : (Fin (m + 1) × Fin (V + 1)) × Fin 2) (x : Vtx m V k) :
    Option (ℕ × Bool) :=
  if x.1 = o.1.1 ∧ x.2.1 = o.1.2 ∧ (cellSlot φ o.1.1 o.1.2).isSome then
    match x.2.2 with
    | .inl _ => none
    | .inr (ℓ, j) =>
      if (ℓ : ℕ) = 2 * o.2 then some (j, false)
      else if (ℓ : ℕ) = 2 * o.2 + 1 then some (j, true) else none
  else none

-- The source of the ladder `o = ((r, s), e)`: fixed vertex $4$ of cell $(r, s)$ (gadget vertex
-- $1$) for $e = 0$, and fixed vertex $5$ (gadget vertex $2$) for $e = 1$.
def gridLp {m V k : ℕ} (o : (Fin (m + 1) × Fin (V + 1)) × Fin 2) : Vtx m V k :=
  (o.1.1, o.1.2, .inl (if o.2 = 0 then 4 else 5))

-- The target of the ladder `o = ((r, s), e)`: fixed vertex $6$ of cell $(r, s)$ (gadget vertex
-- $3$) for $e = 0$, and fixed vertex $4$ (gadget vertex $1$) for $e = 1$.
def gridLq {m V k : ℕ} (o : (Fin (m + 1) × Fin (V + 1)) × Fin 2) : Vtx m V k :=
  (o.1.1, o.1.2, .inl (if o.2 = 0 then 6 else 4))

theorem cellSlot_isSome_imp {φ : CNF} {r s : ℕ} (h : (cellSlot φ r s).isSome) :
    r ≠ 0 ∧ s ≠ 0 := by
  unfold cellSlot at h
  split_ifs at h with h0
  · simp at h
  · omega

set_option linter.flexible false in
-- The case analysis runs over the offsets of the target vertex.
theorem gridMat_ladder_rowA (φ : CNF) {m V k : ℕ} (o : (Fin (m + 1) × Fin (V + 1)) × Fin 2)
    (x : Vtx m V k) (j : ℕ) (hx : gridLv φ o x = some (j, false)) (y : Vtx m V k) :
    (gridMat φ m V k : Matrix _ _ R) x y =
      (if y = x then 1 else 0) + (if y = gridLq o then 1 else 0) +
      (if gridLv φ o y = some (j + 1, false) then 1 else 0) +
      (if gridLv φ o y = some (j, true) ∧ j + 1 < k then 1 else 0) := by
  obtain ⟨⟨r, s⟩, e⟩ := o
  obtain ⟨xr, xs, xo⟩ := x
  obtain ⟨yr, ys, yo⟩ := y
  simp only [gridLv] at hx
  split_ifs at hx with hc
  obtain ⟨rfl, rfl, hlit⟩ := hc
  rcases xo with i | ⟨ℓ, j'⟩
  · simp at hx
  have hne := cellSlot_isSome_imp hlit
  fin_cases e <;> fin_cases ℓ <;> simp at hx <;> obtain rfl := hx <;>
    rcases yo with i' | ⟨ℓ', j''⟩ <;> (try fin_cases i') <;> (try fin_cases ℓ') <;>
    simp [gridMat, vadj, valRule, offKind, offIdx, gridLv, gridLq, selfLoop, activeKind,
      edgeRule, hlit, Fin.val_inj] <;> split_ifs <;> simp_all <;> omega

set_option linter.flexible false in
-- The case analysis runs over the offsets of the target vertex.
theorem gridMat_ladder_rowB (φ : CNF) {m V k : ℕ} (o : (Fin (m + 1) × Fin (V + 1)) × Fin 2)
    (x : Vtx m V k) (j : ℕ) (hx : gridLv φ o x = some (j, true)) (y : Vtx m V k) :
    (gridMat φ m V k : Matrix _ _ R) x y =
      (if y = x then 1 else 0) + (if gridLv φ o y = some (j + 1, false) then 1 else 0) := by
  obtain ⟨⟨r, s⟩, e⟩ := o
  obtain ⟨xr, xs, xo⟩ := x
  obtain ⟨yr, ys, yo⟩ := y
  simp only [gridLv] at hx
  split_ifs at hx with hc
  obtain ⟨rfl, rfl, hlit⟩ := hc
  rcases xo with i | ⟨ℓ, j'⟩
  · simp at hx
  have hne := cellSlot_isSome_imp hlit
  fin_cases e <;> fin_cases ℓ <;> simp at hx <;> obtain rfl := hx <;>
    rcases yo with i' | ⟨ℓ', j''⟩ <;> (try fin_cases i') <;> (try fin_cases ℓ') <;>
    simp [gridMat, vadj, valRule, offKind, offIdx, gridLv, selfLoop, activeKind,
      edgeRule, hlit, Fin.val_inj] <;> split_ifs <;> simp_all

set_option linter.flexible false in
set_option maxHeartbeats 1000000 in
-- The case analysis runs over the offsets of both vertices.
theorem gridMat_ladder_col (φ : CNF) {m V k : ℕ} (o : (Fin (m + 1) × Fin (V + 1)) × Fin 2)
    (x y : Vtx m V k) (j : ℕ) (c : Bool) (hx : gridLv φ o x = none)
    (hy : gridLv φ o y = some (j, c)) :
    (gridMat φ m V k : Matrix _ _ R) x y = if x = gridLp o ∧ c = false ∧ j = 0 then 1 else 0 := by
  obtain ⟨⟨r, s⟩, e⟩ := o
  obtain ⟨xr, xs, xo⟩ := x
  obtain ⟨yr, ys, yo⟩ := y
  simp only [gridLv] at hy
  split_ifs at hy with hc
  obtain ⟨rfl, rfl, hlit⟩ := hc
  rcases yo with i | ⟨ℓ, j'⟩
  · simp at hy
  have hne := cellSlot_isSome_imp hlit
  by_cases hcell : xr = yr ∧ xs = ys
  · obtain ⟨rfl, rfl⟩ := hcell
    fin_cases e <;> fin_cases ℓ <;> simp at hy <;> obtain ⟨rfl, rfl⟩ := hy <;>
      rcases xo with i' | ⟨ℓ', j''⟩ <;> (try fin_cases i') <;> (try fin_cases ℓ') <;>
      simp [gridLv, hlit] at hx <;>
      simp [gridMat, vadj, valRule, offKind, offIdx, gridLp, selfLoop, activeKind,
        edgeRule, hlit, Fin.val_inj]
  · clear hx
    fin_cases e <;> fin_cases ℓ <;> simp at hy <;> obtain ⟨rfl, rfl⟩ := hy <;>
      rcases xo with i' | ⟨ℓ', j''⟩ <;> (try fin_cases i') <;> (try fin_cases ℓ') <;>
      simp [gridMat, vadj, valRule, offKind, offIdx, gridLp, selfLoop, activeKind,
        edgeRule, hlit, Fin.val_inj] <;> (try split_ifs) <;> first | rfl | tauto

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
