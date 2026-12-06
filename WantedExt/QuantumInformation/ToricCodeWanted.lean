/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.PauliGroup
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open scoped Matrix

namespace MathlibExt.QuantumInformation.ToricCodeWanted

open Cslib.CodingTheory

abbrev Vertex (L : ℕ) := ZMod L × ZMod L

abbrev Face (L : ℕ) := ZMod L × ZMod L

/-- An edge starts at a vertex and points right (`false`) or up (`true`).
Distinct wrapped edges remain distinct even when `L = 2`. -/
abbrev Edge (L : ℕ) := Vertex L × Bool

noncomputable def edgeEquiv (L : ℕ) [NeZero L] : Edge L ≃ Fin (2 * L ^ 2) :=
  Fintype.equivFinOfCardEq (by simp [Edge, Vertex, pow_two, mul_comm])

/-- The four edges incident to a vertex, with coordinates taken modulo `L`. -/
def star {L : ℕ} (s : Vertex L) : Finset (Edge L) :=
  {(s, false), ((s.1 - 1, s.2), false), (s, true), ((s.1, s.2 - 1), true)}

/-- The four boundary edges of the face with lower-left corner `p`. -/
def plaquette {L : ℕ} (p : Face L) : Finset (Edge L) :=
  {(p, false), ((p.1, p.2 + 1), false), (p, true), ((p.1 + 1, p.2), true)}

/-- The phase-zero Pauli acting by `X` on a vertex star. -/
noncomputable def vertexCheck {L : ℕ} [NeZero L] (s : Vertex L) :
    PauliGroup (2 * L ^ 2) :=
  ⟨0, fun i => if (edgeEquiv L).symm i ∈ star s then 1 else 0, 0⟩

/-- The phase-zero Pauli acting by `Z` on a face boundary. -/
noncomputable def faceCheck {L : ℕ} [NeZero L] (p : Face L) :
    PauliGroup (2 * L ^ 2) :=
  ⟨0, 0, fun i => if (edgeEquiv L).symm i ∈ plaquette p then 1 else 0⟩

noncomputable def checkTableau (L : ℕ) [NeZero L] : StabilizerTableau (2 * L ^ 2) where
  row i :=
    let (s, isFace) := (edgeEquiv L).symm i
    if isFace then faceCheck s else vertexCheck s

/-- The toric code on the `L × L` square torus, for `L ≥ 2`. There are `L²` vertices,
`L²` faces, and `2L²` edges, numbered by `edgeEquiv`, with one qubit per edge.
The check operators are `A_s = ∏ j ∈ star(s), X_j` and
`B_p = ∏ j ∈ ∂p, Z_j`, represented by `vertexCheck` and `faceCheck`.
The code is their common `+1` eigenspace, using the existing tableau state-space semantics.
Each check has four distinct edges in the indicated star or face boundary; these geometric
supports express the locality used for syndrome measurement. Opposite sides are identified
by the coordinates in `ZMod L`; the nonzero instance follows from `hL`.

Sources: A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303
(2003), 2–30, arXiv:quant-ph/9707021, §2 of the published article (§1 of the arXiv version),
equations (1)–(2) and Figure 1; E. Dennis, A. Kitaev, A. Landahl and J. Preskill,
*Topological quantum memory*, J. Math. Phys. 43 (2002), 4452–4505,
arXiv:quant-ph/0110143, §III.A. -/
theorem_wanted toric_code (L : ℕ) (hL : 2 ≤ L) :
    letI : NeZero L := ⟨by omega⟩
    Fintype.card (Vertex L) = L ^ 2 ∧
    Fintype.card (Face L) = L ^ 2 ∧
    Fintype.card (Edge L) = 2 * L ^ 2 ∧
    (∀ s : Vertex L, (star s).card = 4) ∧
    (∀ p : Face L, (plaquette p).card = 4) ∧
    ∀ ψ : (Fin (2 * L ^ 2) → ZMod 2) → ℂ,
      ψ ∈ (checkTableau L).stateSpace ↔
        (∀ s : Vertex L, (vertexCheck s).toMatrix *ᵥ ψ = ψ) ∧
        (∀ p : Face L, (faceCheck p).toMatrix *ᵥ ψ = ψ)

end MathlibExt.QuantumInformation.ToricCodeWanted
