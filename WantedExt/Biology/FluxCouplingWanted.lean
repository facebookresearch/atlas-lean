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

/-- Steady-state flux cone of the metabolic network `(S, Irr)`: the flux vectors
`v` with `S v = 0` that are nonnegative on every irreversible reaction. -/
def fluxCone {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n)) :
    Set (Fin n → ℝ) :=
  {v | S.mulVec v = 0 ∧ ∀ i ∈ Irr, 0 ≤ v i}

/-- A reaction `i` is blocked if every steady-state flux vector vanishes at `i`. -/
def IsBlocked {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n))
    (i : Fin n) : Prop :=
  ∀ v ∈ fluxCone S Irr, v i = 0

/-- Directional coupling `i →⁼⁰ j`: every steady-state flux vector vanishing at
`i` also vanishes at `j`. -/
def DirectionalCoupling {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∀ v ∈ fluxCone S Irr, v i = 0 → v j = 0

/-- Partial coupling `i ↔⁼⁰ j`: every steady-state flux vector vanishes at `i`
if and only if it vanishes at `j`. -/
def PartialCoupling {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∀ v ∈ fluxCone S Irr, (v i = 0 ↔ v j = 0)

/-- Full coupling `i ~ j`: flux through `j` is a fixed nonzero multiple of flux
through `i` on every steady-state flux vector. -/
def FullyCoupled {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∃ lam : ℝ, lam ≠ 0 ∧ ∀ v ∈ fluxCone S Irr, v j = lam * v i

/-- Uncoupling witness `i ↦ j`: a steady-state flux vector vanishing at `i`
but not at `j`. -/
def UncouplingWitness {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∃ v ∈ fluxCone S Irr, v i = 0 ∧ v j ≠ 0

/-- **Kernel test for full coupling.** If no reaction of `(S, Irr)` is blocked,
then reactions `i` and `j` are fully coupled if and only if there is a nonzero
`λ` with `v i = λ * v j` for every `v ∈ ker S` (formalized as
`LinearMap.ker S.mulVecLin`). Thus, after blocked reactions are removed, all
fully coupled pairs can be read off a basis of the null space of `S`, without
any linear programming.

Context from the page (not stated here): full coupling implies partial
coupling, partial coupling is the conjunction of the two directional
couplings, directional coupling is transitive, and the fully reversible,
pseudo-irreversible, sign-constant/unblocked-irreversible and blocked reactions
partition the reaction set.

Sources: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool
for the computation of flux coupling in genome-scale metabolic networks", BMC
Bioinformatics 13 (2012) 57, Eq. (1), Definitions 1–3 and Lemma 1,
https://doi.org/10.1186/1471-2105-13-57; A. P. Burgard, E. V. Nikolaev,
C. H. Schilling and C. D. Maranas, "Flux coupling analysis of genome-scale
metabolic network reconstructions", Genome Research 14 (2004) 301–312,
https://doi.org/10.1101/gr.1926504. -/
public theorem_wanted fullyCoupled_iff_kernel (m n : ℕ)
    (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n)) (i j : Fin n)
    (h : ∀ k, ¬IsBlocked S Irr k) :
    FullyCoupled S Irr i j ↔
      ∃ lam : ℝ, lam ≠ 0 ∧ ∀ v ∈ LinearMap.ker S.mulVecLin, v i = lam * v j

end WantedExt.Biology.FluxCouplingWanted
