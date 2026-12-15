/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGapWireRows

/-!
# The addresses and rows of all gaps in a switch chain

The running right base begins immediately after the input vertices and advances by `q-1` after
an interior layer. The last gap uses the output boundary. Each gap visits all wires in order.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

/-- The left and right addresses of one gap. -/
abbrev GapAddress := LayerAddress × LayerAddress

/-- The next gap consumes one switch pair, or emits the final output-boundary gap. -/
def chainAddresses {q : ℕ} (left : LayerAddress) (base stride : ℕ) :
    List (Fin q × Fin q) → List GapAddress
  | [] => [(left, (base, q, q))]
  | p :: ps =>
    let right := (base, p.1.val, p.2.val)
    (left, right) :: chainAddresses right (base + stride) stride ps

/-- The edge list produced by the schedule scan, retaining the position of every wire. -/
def wireChainRows {q : ℕ} (left : LayerAddress) (base stride : ℕ) (ps : List (Fin q × Fin q)) :
    List (ℕ × ℕ) := (chainAddresses left base stride ps).flatMap (fun x => gapWireRows x.1 x.2 q)

/-- There is one gap before each switch and one final gap. -/
@[simp] theorem chainAddresses_length {q : ℕ} (left : LayerAddress) (base stride : ℕ)
    (ps : List (Fin q × Fin q)) : (chainAddresses left base stride ps).length = ps.length + 1 := by
  induction ps generalizing left base with
  | nil => rfl
  | cons p ps ih => simp [chainAddresses, ih]

/-- Right-side addresses are the specified layer at that index, or the end boundary. -/
def chainRightAt {q : ℕ} (base stride : ℕ) (ps : List (Fin q × Fin q)) (g : ℕ) : LayerAddress :=
  match ps[g]? with
  | some p => (base + g * stride, p.1.val, p.2.val)
  | none => (base + g * stride, q, q)

/-- The left address is either the input boundary or the preceding gap's right address. -/
def chainLeftAt {q : ℕ} (left : LayerAddress) (base stride : ℕ) (ps : List (Fin q × Fin q)) :
    ℕ → LayerAddress
  | 0 => left
  | g + 1 => chainRightAt base stride ps g

/-- Addressing a cons tail adds exactly one stride to its base. -/
theorem chainRightAt_cons_succ {q : ℕ} (base stride : ℕ) (p : Fin q × Fin q)
    (ps : List (Fin q × Fin q)) (g : ℕ) :
    chainRightAt base stride (p :: ps) (g + 1) = chainRightAt (base + stride) stride ps g := by
  simp only [chainRightAt, List.getElem?_cons_succ, Nat.succ_mul, Nat.add_assoc]
  have h : base + (g * stride + stride) = base + (stride + g * stride) := by omega
  rw [h]

/-- The recursive traversal's address at a gap is exactly the indexed mathematical address. -/
theorem chainAddresses_getElem {q : ℕ} (left : LayerAddress) (base stride : ℕ)
    (ps : List (Fin q × Fin q)) (g : ℕ) (hg : g < (chainAddresses left base stride ps).length) :
    (chainAddresses left base stride ps)[g] =
      (chainLeftAt left base stride ps g, chainRightAt base stride ps g) := by
  induction ps generalizing left base g with
  | nil =>
    have h : g = 0 := by simp at hg; omega
    subst g
    simp [chainAddresses, chainLeftAt, chainRightAt]
  | cons p ps ih =>
    cases g with
    | zero => simp [chainAddresses, chainLeftAt, chainRightAt]
    | succ g =>
      let right : LayerAddress := (base, p.1.val, p.2.val)
      have ht : g < (chainAddresses right (base + stride) stride ps).length := by
        simpa only [chainAddresses, List.length_cons, Nat.succ_lt_succ_iff] using hg
      change (chainAddresses right (base + stride) stride ps)[g] = _
      rw [ih right (base + stride) g ht, chainRightAt_cons_succ]
      congr 1
      cases g with
      | zero => simp [right, chainLeftAt, chainRightAt]
      | succ g => simp only [chainLeftAt, chainRightAt_cons_succ]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
