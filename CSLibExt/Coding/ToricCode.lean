/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup

/-!
# Toric code

For `L ≥ 2`, vertices and faces of the square torus are pairs of coordinates in `ZMod L`.
An edge is its starting vertex and a direction (`false` for horizontal, `true` for vertical).
Coordinates wrap modulo `L`. In particular, at `L = 2` the two parallel edges between the same
vertices have different starting vertices and remain distinct. The `2 * L^2` edge labels index
one qubit each. The code is the common `+1` eigenspace of the pure `X` star checks and pure `Z`
plaquette checks, each supported on four distinct edges.

## References

- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Annals of Physics 303 (2003),
  2–30, §2, equations (1)–(2) and Figure 1.
- Eric Dennis, Alexei Kitaev, Andrew Landahl and John Preskill, *Topological quantum memory*,
  Journal of Mathematical Physics 43 (2002), 4452–4505, §III.A.
-/

namespace Cslib.CodingTheory

open scoped Matrix

/-- **Number of torus edges.** For nonzero `L`, a starting vertex and one of two directions
label `2 * L^2` edges. -/
public theorem toric_edge_card (L : ℕ) [NeZero L] :
    Fintype.card ((ZMod L × ZMod L) × Bool) = 2 * L ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, pow_two, mul_comm]

private def toricTableau {L : ℕ} (e : ((ZMod L × ZMod L) × Bool) ≃ Fin (2 * L ^ 2)) :
    StabilizerTableau (2 * L ^ 2) where
  row j :=
    let ((x, y), isFace) := e.symm j
    if isFace then
      ⟨0, 0, fun i ↦ if e.symm i ∈
        ({((x, y), false), ((x, y + 1), false), ((x, y), true), ((x + 1, y), true)} : Finset _) then
          1 else 0⟩
    else
      ⟨0, fun i ↦ if e.symm i ∈
        ({((x, y), false), ((x - 1, y), false), ((x, y), true), ((x, y - 1), true)} : Finset _) then
          1 else 0, 0⟩

/-- **Toric code.** For `2 ≤ L`, the `L × L` square torus has vertices and faces indexed by
`ZMod L × ZMod L`. Its `2 * L ^ 2` qubits are indexed by edges `((x, y), d)`: the edge starts
at `(x, y)` and goes one step right for `d = false` or one step up for `d = true`, modulo `L`.
The code is the joint `+1` eigenspace of the vertex and face checks. At vertex `(x, y)`, the
check is the product of `X` on the two horizontal edges starting at `(x, y)` and `(x - 1, y)`
and the two vertical edges at `(x, y)` and `(x, y - 1)`. At the face with lower-left corner
`(x, y)`, the check is the product of `Z` on the horizontals at `(x, y)` and `(x, y + 1)` and
verticals at `(x, y)` and `(x + 1, y)`. The basis uses `Fintype.equivFinOfCardEq` to label
edges by `Fin (2 * L ^ 2)`; even at `L = 2`, different wrapped edges are not identified.

Source: Kitaev, *Fault-tolerant quantum computation by anyons*, Annals of Physics 303 (2003),
§2, equations (1)–(2) and Figure 1; Dennis, Kitaev, Landahl and Preskill, *Topological quantum
memory*, Journal of Mathematical Physics 43 (2002), §III.A. -/
public noncomputable def toricCode (L : ℕ) (hL : 2 ≤ L) :
    Submodule ℂ ((Fin (2 * L ^ 2) → ZMod 2) → ℂ) := by
  letI : NeZero L := ⟨by omega⟩
  exact (toricTableau (Fintype.equivFinOfCardEq (toric_edge_card L))).stateSpace

private theorem phaseZero_toMatrix {n : ℕ} (a b : Fin n → ZMod 2) :
    (PauliGroup.toMatrix ⟨0, a, b⟩) = CSS.pauli a b := by
  simp [PauliGroup.toMatrix]

/-- **Toric-code membership.** For `L ≥ 2`, a complex state of the edge qubits belongs to the
code exactly when the phase-zero `X` Paulis of every vertex and the phase-zero `Z` Paulis of
every face fix it. The unphased matrices `CSS.pauli` act on the binary supports listed here. -/
public theorem mem_toricCode_iff (L : ℕ) (hL : 2 ≤ L) (ψ : (Fin (2 * L ^ 2) → ZMod 2) → ℂ) :
    letI : NeZero L := ⟨by omega⟩
    let e := Fintype.equivFinOfCardEq (toric_edge_card L)
    ψ ∈ toricCode L hL ↔
      (∀ x y : ZMod L,
        CSS.pauli (fun i ↦ if e.symm i ∈
          ({((x, y), false), ((x - 1, y), false), ((x, y), true), ((x, y - 1), true)} : Finset _)
            then 1 else 0) 0 *ᵥ ψ = ψ) ∧
      (∀ x y : ZMod L,
        CSS.pauli 0 (fun i ↦ if e.symm i ∈
          ({((x, y), false), ((x, y + 1), false), ((x, y), true), ((x + 1, y), true)} : Finset _)
            then 1 else 0) *ᵥ ψ = ψ) := by
  dsimp only
  let _ : NeZero L := ⟨by omega⟩
  let e := Fintype.equivFinOfCardEq (toric_edge_card L)
  change ψ ∈ (toricTableau e).stateSpace ↔ _
  rw [StabilizerTableau.mem_stateSpace_iff]
  constructor
  · intro h
    constructor
    · intro x y
      simpa only [toricTableau, Equiv.symm_apply_apply, Bool.false_eq_true, ite_false,
        phaseZero_toMatrix] using h (e ((x, y), false))
    · intro x y
      simpa only [toricTableau, Equiv.symm_apply_apply, ite_true, phaseZero_toMatrix] using
        h (e ((x, y), true))
  · rintro ⟨hs, hp⟩ j
    rcases he : e.symm j with ⟨⟨x, y⟩, d⟩
    cases d
    · simpa only [toricTableau, he, Bool.false_eq_true, ite_false, phaseZero_toMatrix] using hs x y
    · simpa only [toricTableau, he, ite_true, phaseZero_toMatrix] using hp x y

/-- **Four edges per check.** For `L ≥ 2`, the four labelled edges in the star at `(x, y)` and
the four on the face based at `(x, y)` are distinct within each support. -/
public theorem toric_check_support_card {L : ℕ} (hL : 2 ≤ L) (x y : ZMod L) :
    let s : Finset ((ZMod L × ZMod L) × Bool) :=
      {((x, y), false), ((x - 1, y), false), ((x, y), true), ((x, y - 1), true)}
    let p : Finset ((ZMod L × ZMod L) × Bool) :=
      {((x, y), false), ((x, y + 1), false), ((x, y), true), ((x + 1, y), true)}
    s.card = 4 ∧ p.card = 4 := by
  dsimp only
  let _ : Fact (1 < L) := ⟨by omega⟩
  have hx : x ≠ x - 1 := fun h ↦ one_ne_zero (sub_eq_self.mp h.symm)
  have hy : y ≠ y - 1 := fun h ↦ one_ne_zero (sub_eq_self.mp h.symm)
  have hx' : x ≠ x + 1 := fun h ↦ one_ne_zero (add_eq_left.mp h.symm)
  have hy' : y ≠ y + 1 := fun h ↦ one_ne_zero (add_eq_left.mp h.symm)
  constructor <;> rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem] <;> simp [hx, hy, hx', hy']

end Cslib.CodingTheory
