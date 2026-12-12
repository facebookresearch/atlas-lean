/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-! # Coulson–Longuet-Higgins alternant polarizability sign theorem -/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Matrix

/-- The Hückel matrix with atom-dependent Coulomb integrals,
`H(α) = diag(α_1, …, α_n) + β A`, for an adjacency matrix `A` and a fixed resonance integral `β`.

Source: C. A. Coulson and H. C. Longuet-Higgins, *The electronic structure of conjugated systems
I. General theory*, Proc. R. Soc. Lond. A 191 (1947) 39–60,
https://doi.org/10.1098/rspa.1947.0102. -/
def coulombVariedHuckelMatrix {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (β : ℝ) (α : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal α + β • A

/-- **Coulson–Longuet-Higgins polarizability sign theorem.** Let `G` be bipartite with parts
`V₊ = S`, `V₋ = Sᶜ`, `n ≥ 2` vertices and nonsingular adjacency matrix `A` (no nonbonding orbitals,
so `n` is even), `ε_r = partSign S r`, `β < 0`, and `H(α) = diag(α) + β A`. Place `n` electrons in
the `n / 2` lowest orbitals of `H(α)` and let `q_r(α) = 2 ∑_{j ≤ n/2} c_{jr}²`. Near the point with
all `α_s = α₀`, on the box `|α_s - α₀| < ε`:

* the `n / 2` lowest orbitals are separated from the rest by a gap (for every orthonormal
  eigendecomposition `H(α) = U diag(μ) Uᵀ` some set `O` of `n / 2` orbitals lies strictly below the
  others), and for every orthonormal eigendecomposition and every choice `O` of `n / 2` lowest
  orbitals, `q_r(α) = 2 ∑_{i ∈ O} (U r i)²` (so `q_r` is well defined, basis independent);
* each `q_r` is smooth (`C^∞`) on the box.

For the atom–atom polarizabilities `π_rs = ∂ q_r / ∂ α_s` at that point and any orthonormal
eigendecomposition `A = U diag(μ) Uᵀ`, the function `t ↦ ((e^{-t A} P₊)_rs)²` (with `P₊` the
spectral projection onto positive eigenvalues of `A`, computed through `spectralCalculus`) is
integrable on `(0, ∞)` and

* `π_rs = (4 ε_r ε_s / β) ∫_0^∞ ((e^{-t A} P₊)_rs)² dt`;
* `π_rs = π_sr`; `π_rs ≤ 0` if `r`, `s` have the same parity; `π_rs ≥ 0` if they have opposite
  parity; `π_rr < 0`;
* `π_rs = 0` iff `(Q_ν)_rs = 0` for every `ν > 0`, where `Q_ν` is the projection onto the
  `ν`-eigenspace of `A` (zero unless `ν` is an eigenvalue).

Measured in units of `β⁻¹`, i.e. for `β π_rs`, all signs reverse.

Sources: Charles Alfred Coulson and Hugh Christopher Longuet-Higgins, *The electronic structure of
conjugated systems I. General theory*, Proc. R. Soc. Lond. A 191(1024) (1947) 39–60,
https://doi.org/10.1098/rspa.1947.0102; Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts
in Organic Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted coulsonLonguetHiggins_polarizability {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (α₀ β : ℝ) :
    G.IsBipartiteWith S Sᶜ → 2 ≤ Fintype.card V → (G.adjMatrix ℝ).det ≠ 0 → β < 0 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ q : (V → ℝ) → V → ℝ,
        (∀ α : V → ℝ, (∀ s : V, |α s - α₀| < ε) →
          ∀ (U : Matrix V V ℝ) (μ : V → ℝ),
            IsOrthonormalEigendecomposition (coulombVariedHuckelMatrix (G.adjMatrix ℝ) β α) U μ →
              (∃ O : Finset V, 2 * O.card = Fintype.card V ∧ ∀ i ∈ O, ∀ j ∉ O, μ i < μ j) ∧
              ∀ O : Finset V, 2 * O.card = Fintype.card V → (∀ i ∈ O, ∀ j ∉ O, μ i ≤ μ j) →
                ∀ r : V, q α r = 2 * ∑ i ∈ O, U r i ^ 2) ∧
        (∀ r : V, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun α : V → ℝ => q α r)
          {α : V → ℝ | ∀ s : V, |α s - α₀| < ε}) ∧
        ∀ (U : Matrix V V ℝ) (μ : V → ℝ), IsOrthonormalEigendecomposition (G.adjMatrix ℝ) U μ →
          let kernel : ℝ → V → V → ℝ := fun t r s =>
            spectralCalculus U μ (fun x => if 0 < x then Real.exp (-(t * x)) else 0) r s
          let pol : V → V → ℝ := fun r s =>
            fderiv ℝ (fun α : V → ℝ => q α r) (fun _ => α₀) (Pi.single s 1)
          (∀ r s : V, MeasureTheory.IntegrableOn (fun t => kernel t r s ^ 2) (Set.Ioi 0)) ∧
          (∀ r s : V, pol r s = 4 * partSign S r * partSign S s / β *
            ∫ t in Set.Ioi (0 : ℝ), kernel t r s ^ 2) ∧
          (∀ r s : V, pol r s = pol s r) ∧
          (∀ r s : V, (r ∈ S ↔ s ∈ S) → pol r s ≤ 0) ∧
          (∀ r s : V, (r ∈ S ↔ s ∉ S) → 0 ≤ pol r s) ∧
          (∀ r : V, pol r r < 0) ∧
          ∀ r s : V, (pol r s = 0 ↔
            ∀ ν : ℝ, 0 < ν → spectralCalculus U μ (fun x => if x = ν then 1 else 0) r s = 0)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
