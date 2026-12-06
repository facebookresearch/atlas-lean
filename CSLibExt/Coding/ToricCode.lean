/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Toric code

For `L ≥ 2`, vertices and faces of the square torus are pairs of coordinates in `ZMod L`.
An edge is its starting vertex and a direction (`false` for horizontal, `true` for vertical).
Coordinates wrap modulo `L`. In particular, at `L = 2` the two parallel edges between the same
vertices have different starting vertices and remain distinct. The `2 * L^2` edge labels index
one qubit each, with the direction changing fastest. The code is the common `+1` eigenspace of
the pure `X` star checks and pure `Z` plaquette checks, each supported on four distinct edges.

## References

- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Annals of Physics 303 (2003),
  2–30, §2, equations (1)–(2) and Figure 1.
- Eric Dennis, Alexei Kitaev, Andrew Landahl and John Preskill, *Topological quantum memory*,
  Journal of Mathematical Physics 43 (2002), 4452–4505, §III.A.
-/

namespace Cslib.CodingTheory

open scoped Matrix

namespace ToricCode

/-- **Torus edge labels.** The edge `((x, y), d)` starts at `(x, y)` modulo `L` and goes right
for `d = false` or up for `d = true`. Edges with different labels are distinct even if they
have the same unordered endpoints. -/
public abbrev Edge (L : ℕ) := (ZMod L × ZMod L) × Bool

/-- **Number of torus edges.** For nonzero `L`, there are `2 * L ^ 2` edge labels. -/
public theorem card_edge (L : ℕ) [NeZero L] : Fintype.card (Edge L) = 2 * L ^ 2 := by
  simp [Edge, Fintype.card_prod, ZMod.card, pow_two, mul_comm]

/-- **Edge numbering.** For nonzero `L`, number edges by the coordinate representatives
`x.val`, then `y.val`, then direction (horizontal before vertical). The index of `((x, y), d)`
is `2 * (L * x.val + y.val)` plus `0` for horizontal or `1` for vertical. -/
@[expose] public def edgeEquiv (L : ℕ) [NeZero L] : Edge L ≃ Fin (2 * L ^ 2) :=
  ((Equiv.prodCongr
    ((Equiv.prodCongr (ZMod.finEquiv L).symm.toEquiv (ZMod.finEquiv L).symm.toEquiv).trans
      finProdFinEquiv) finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (by rw [pow_two, Nat.mul_comm]))

/-- **Value of an edge index.** For nonzero `L`, the direction bit changes fastest, followed by
`y`, then `x`. -/
public theorem edgeEquiv_val (L : ℕ) [NeZero L] (x y : ZMod L) (d : Bool) :
    (edgeEquiv L ((x, y), d)).val = (if d then 1 else 0) + 2 * (y.val + L * x.val) := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => cases d <;> rfl

/-- **Vertex star.** The edges meeting `(x, y)`: the horizontal edges starting at `(x, y)`
and `(x - 1, y)`, and the vertical edges starting at `(x, y)` and `(x, y - 1)`. -/
@[expose] public def star {L : ℕ} (x y : ZMod L) : Finset (Edge L) :=
  {((x, y), false), ((x - 1, y), false), ((x, y), true), ((x, y - 1), true)}

/-- **Plaquette boundary.** The edges of the face based at `(x, y)`: the horizontal edges at
`(x, y)` and `(x, y + 1)`, and the vertical edges at `(x, y)` and `(x + 1, y)`. -/
@[expose] public def plaquette {L : ℕ} (x y : ZMod L) : Finset (Edge L) :=
  {((x, y), false), ((x, y + 1), false), ((x, y), true), ((x + 1, y), true)}

/-- **Edges in a vertex star.** Membership in `star x y` is equality to one of its two
horizontal or two vertical edge labels. -/
public theorem mem_star_iff {L : ℕ} {e : Edge L} {x y : ZMod L} :
    e ∈ star x y ↔
      e = ((x, y), false) ∨ e = ((x - 1, y), false) ∨
      e = ((x, y), true) ∨ e = ((x, y - 1), true) := by
  simp [star]

/-- **Edges in a plaquette boundary.** Membership in `plaquette x y` is equality to one of
its two horizontal or two vertical edge labels. -/
public theorem mem_plaquette_iff {L : ℕ} {e : Edge L} {x y : ZMod L} :
    e ∈ plaquette x y ↔
      e = ((x, y), false) ∨ e = ((x, y + 1), false) ∨
      e = ((x, y), true) ∨ e = ((x + 1, y), true) := by
  simp [plaquette]

/-- **Vertex check.** For nonzero `L`, the phase-zero Pauli with `X` on the star of `(x, y)`
and identity on all other edges. -/
@[expose] public def vertexCheck {L : ℕ} [NeZero L] (x y : ZMod L) :
    PauliGroup (2 * L ^ 2) :=
  ⟨0, fun i ↦ if (edgeEquiv L).symm i ∈ star x y then 1 else 0, 0⟩

/-- **Face check.** For nonzero `L`, the phase-zero Pauli with `Z` on the plaquette based
at `(x, y)` and identity on all other edges. -/
@[expose] public def faceCheck {L : ℕ} [NeZero L] (x y : ZMod L) :
    PauliGroup (2 * L ^ 2) :=
  ⟨0, 0, fun i ↦ if (edgeEquiv L).symm i ∈ plaquette x y then 1 else 0⟩

/-- **Vertex check bit on an edge.** For nonzero `L`, the `X` bit indexed by `e` is one on
the star and zero off it. -/
public theorem vertexCheck_x_edge {L : ℕ} [NeZero L] (x y : ZMod L) (e : Edge L) :
    (vertexCheck x y).x (edgeEquiv L e) = if e ∈ star x y then 1 else 0 := by
  simp [vertexCheck]

/-- **Face check bit on an edge.** For nonzero `L`, the `Z` bit indexed by `e` is one on
the plaquette boundary and zero off it. -/
public theorem faceCheck_z_edge {L : ℕ} [NeZero L] (x y : ZMod L) (e : Edge L) :
    (faceCheck x y).z (edgeEquiv L e) = if e ∈ plaquette x y then 1 else 0 := by
  simp [faceCheck]

private theorem phaseZero_toMatrix {n : ℕ} (a b : Fin n → ZMod 2) :
    (PauliGroup.toMatrix ⟨0, a, b⟩) = CSS.pauli a b := by
  simp [PauliGroup.toMatrix]

/-- **Vertex check on amplitudes.** For nonzero `L`, the star check permutes the amplitudes
by translating the basis bit string by its `X` mask. -/
public theorem vertexCheck_mulVec_apply {L : ℕ} [NeZero L] (x y : ZMod L)
    (ψ : (Fin (2 * L ^ 2) → ZMod 2) → ℂ) (u : Fin (2 * L ^ 2) → ZMod 2) :
    ((vertexCheck x y).toMatrix *ᵥ ψ) u = ψ (u + (vertexCheck x y).x) := by
  simp [vertexCheck, phaseZero_toMatrix, CSS.pauli_mulVec_apply, CSS.sign_zero]

/-- **Face check on amplitudes.** For nonzero `L`, the plaquette check multiplies each
amplitude by the sign of the parity of its bit string on the plaquette boundary. -/
public theorem faceCheck_mulVec_apply {L : ℕ} [NeZero L] (x y : ZMod L)
    (ψ : (Fin (2 * L ^ 2) → ZMod 2) → ℂ) (u : Fin (2 * L ^ 2) → ZMod 2) :
    ((faceCheck x y).toMatrix *ᵥ ψ) u = CSS.sign ((faceCheck x y).z ⬝ᵥ u) * ψ u := by
  simp [faceCheck, phaseZero_toMatrix, CSS.pauli_mulVec_apply]

private def tableau (L : ℕ) [NeZero L] : StabilizerTableau (2 * L ^ 2) where
  row i :=
    let ((x, y), isFace) := (edgeEquiv L).symm i
    if isFace then faceCheck x y else vertexCheck x y

end ToricCode

open ToricCode

/-- **Toric code.** For `2 ≤ L`, the `L × L` square torus has vertices and faces indexed by
`ZMod L × ZMod L`. The `2 * L ^ 2` qubits are indexed by `ToricCode.Edge L` through
`ToricCode.edgeEquiv L`. The code is the joint `+1` eigenspace of all the vertex checks
(`X` on the incident edges) and face checks (`Z` on the boundary edges). At `L = 2`, distinct
wrapped edges retain distinct qubit indices.

Source: Kitaev, *Fault-tolerant quantum computation by anyons*, Annals of Physics 303 (2003),
§2, equations (1)–(2) and Figure 1; Dennis, Kitaev, Landahl and Preskill, *Topological quantum
memory*, Journal of Mathematical Physics 43 (2002), §III.A. -/
public noncomputable def toricCode (L : ℕ) (hL : 2 ≤ L) :
    Submodule ℂ ((Fin (2 * L ^ 2) → ZMod 2) → ℂ) := by
  letI : NeZero L := ⟨by omega⟩
  exact (ToricCode.tableau L).stateSpace

/-- **Toric-code membership.** For `L ≥ 2`, a state belongs to the code exactly when every
vertex-check matrix and every face-check matrix fixes it. -/
public theorem mem_toricCode_iff (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (ψ : (Fin (2 * L ^ 2) → ZMod 2) → ℂ) :
    ψ ∈ toricCode L hL ↔
      (∀ x y : ZMod L, (vertexCheck x y).toMatrix *ᵥ ψ = ψ) ∧
      (∀ x y : ZMod L, (faceCheck x y).toMatrix *ᵥ ψ = ψ) := by
  change ψ ∈ (ToricCode.tableau L).stateSpace ↔ _
  rw [StabilizerTableau.mem_stateSpace_iff]
  constructor
  · intro h
    constructor
    · intro x y
      simpa only [ToricCode.tableau, Equiv.symm_apply_apply, Bool.false_eq_true, ite_false] using
        h (edgeEquiv L ((x, y), false))
    · intro x y
      simpa only [ToricCode.tableau, Equiv.symm_apply_apply, ite_true] using
        h (edgeEquiv L ((x, y), true))
  · rintro ⟨hs, hp⟩ j
    rcases he : (edgeEquiv L).symm j with ⟨⟨x, y⟩, d⟩
    cases d
    · simpa only [ToricCode.tableau, he, Bool.false_eq_true, ite_false] using hs x y
    · simpa only [ToricCode.tableau, he, ite_true] using hp x y

/-- **Four edges per check.** For `L ≥ 2`, the star and the plaquette based at `(x, y)`
each contain exactly four distinct edges. -/
public theorem toric_check_support_card {L : ℕ} (hL : 2 ≤ L) (x y : ZMod L) :
    (star x y).card = 4 ∧ (plaquette x y).card = 4 := by
  simp only [ToricCode.star, plaquette]
  let _ : Fact (1 < L) := ⟨by omega⟩
  have hx : x ≠ x - 1 := fun h ↦ one_ne_zero (sub_eq_self.mp h.symm)
  have hy : y ≠ y - 1 := fun h ↦ one_ne_zero (sub_eq_self.mp h.symm)
  have hx' : x ≠ x + 1 := fun h ↦ one_ne_zero (add_eq_left.mp h.symm)
  have hy' : y ≠ y + 1 := fun h ↦ one_ne_zero (add_eq_left.mp h.symm)
  constructor <;> rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem] <;> simp [hx, hy, hx', hy']

end Cslib.CodingTheory
