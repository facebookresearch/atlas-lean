/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Domains.Biology.FluxCoupling

/-!
# Flux coupling relations and the kernel test for full coupling

A metabolic network is a stoichiometric matrix `S` with `m` rows (internal
metabolites) and `n` columns (reactions) together with the set `Irr` of
irreversible reactions. Its steady-state flux cone is
`C = {v : S v = 0, v i ≥ 0 for i ∈ Irr}`. Reactions are indexed by `Fin n`
(the page writes `{1, …, n}`).
-/

@[expose] public section

namespace WantedExt.Biology.FluxCouplingWanted

/-- Directional coupling `i →⁼⁰ j`: `v_i = 0` implies `v_j = 0` for every `v` in the flux cone `C`.
The source defines it for unblocked reactions `i` and `j`; here it is defined for every pair.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Definition 2. -/
def DirectionalCoupling {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∀ v ∈ fluxCone S Irr, v i = 0 → v j = 0

/-- Partial coupling `i ↔⁼⁰ j`: `v_i = 0` if and only if `v_j = 0`, for every `v` in the flux cone
`C`. The source defines it for unblocked reactions `i` and `j`; here it is defined for every pair.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Definition 2. -/
def PartialCoupling {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∀ v ∈ fluxCone S Irr, (v i = 0 ↔ v j = 0)

/-- Uncoupling witness `i ↦ j`: some `v` in the flux cone `C` has `v_i = 0` and `v_j ≠ 0`. The
source defines it for unblocked reactions `i` and `j`; here it is defined for every pair.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Definition 2. -/
def UncouplingWitness {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∃ v ∈ fluxCone S Irr, v i = 0 ∧ v j ≠ 0

end WantedExt.Biology.FluxCouplingWanted
