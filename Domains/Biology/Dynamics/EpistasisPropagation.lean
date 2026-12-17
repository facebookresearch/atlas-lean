/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# First-order reaction networks: generator, two-port modules and reduced rates

The generator of first-order kinetics, two-port modules, the effective rates after eliminating a set
of internal metabolites, and the epistasis coefficient, used by the statements on epistasis in
metabolic networks (`WantedExt/Biology/EpistasisPropagationWanted.lean` and
`WantedExt/Biology/SerialParallelEpistasisWanted.lean`). They keep the namespace of the first.

Source: S. Kryazhimskiy, "Emergence and propagation of epistasis in metabolic networks", eLife 10
(2021), e60200. https://doi.org/10.7554/eLife.60200
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.EpistasisPropagationWanted

open Finset Matrix

/-- The generator of the first-order kinetics with rates `k`, where `k i j` is the rate of `i → j`:
the matrix whose off-diagonal entry `(i, j)` is `k j i` and whose diagonal entry `(i, i)` is
`-∑ l, k i l` (the sum includes `l = i`). It acts on concentration columns, so when every `k i i` is
`0` (as `epistasis_propagation` assumes), `generator k *ᵥ S` is the vector of rates of change of the
concentrations `S`. -/
noncomputable def generator {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) : Matrix V V ℝ :=
  fun i j => if i = j then -(∑ l, k i l) else k j i

noncomputable def internalMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (I : Finset V) : Matrix I I ℝ :=
  (generator k).submatrix Subtype.val Subtype.val

/-- A module has two distinct ports and no other connections to its exterior. -/
def IsTwoPortModule {V : Type*} [DecidableEq V] (k : V → V → ℝ)
    (I : Finset V) (a b : V) : Prop :=
  a ≠ b ∧ a ∉ I ∧ b ∉ I ∧
    ∀ i ∈ I, ∀ j ∉ I, j ≠ a → j ≠ b → k i j = 0 ∧ k j i = 0

/-- Off-diagonal rates after Schur-complement elimination of `I`; eliminated vertices
remain as isolated vertices. The effective forward rate of a module is `reducedRate k I a b`. -/
noncomputable def reducedRate {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (I : Finset V) : V → V → ℝ :=
  fun i j => if i ∈ I ∨ j ∈ I ∨ i = j then 0 else
    k i j - ∑ u : I, ∑ v : I, k u j * (internalMatrix k I)⁻¹ u v * k i v

/-- The epistasis coefficient `(dAB - dA - dB) / (2 * dA * dB)` of two mutations with relative
effects `dA`, `dB` and joint relative effect `dAB` (Kryazhimskiy 2021, Equation 5). Meaningful when
`dA ≠ 0` and `dB ≠ 0`. -/
noncomputable def epistasis (dA dB dAB : ℝ) : ℝ :=
  (dAB - dA - dB) / (2 * dA * dB)

end WantedExt.Biology.EpistasisPropagationWanted
