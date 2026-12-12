/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Wei–Prater exact linearization and monotone relaxation for monomolecular systems

A reversible first-order reaction network on `n + 1` species that obeys detailed balance at a
positive concentration `c*` has a rate matrix `K` similar, via `D^{1/2} = diag(√c*)`, to a
symmetric negative semidefinite matrix. Hence `K` is diagonalizable with real nonpositive
eigenvalues, the eigenvalue `0` is simple with eigenvector `c*`, and every solution of
`ċ = K c` is an explicit superposition of straight-line modes relaxing monotonically to
equilibrium.

Conventions: species are indexed by `Fin (n + 1)` (so there is at least one species), and
`k i j` is the rate constant of the step `A_j → A_i` for `i ≠ j`; the diagonal entries of `k`
are ignored. The nonzero modes are indexed by `Fin n`, so `n` here is the `n - 1` of the
source statement.

Sources: J. Wei and C. D. Prater, *The structure and analysis of complex reaction systems*,
Advances in Catalysis 13 (1962), 203–392, https://doi.org/10.1016/s0360-0564(08)60289-8.
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open Matrix

/-- The rate matrix `K` of a monomolecular network with rate constants `k i j` for the steps
`A_j → A_i` (`i ≠ j`): `K i j = k i j` off the diagonal and `K j j = -∑_{i ≠ j} k i j`, so
every column of `K` sums to zero. The diagonal entries of `k` are not used.

Sources: J. Wei and C. D. Prater, Advances in Catalysis 13 (1962), 203–392,
https://doi.org/10.1016/s0360-0564(08)60289-8. -/
noncomputable def weiPraterRateMatrix {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then -∑ l ∈ Finset.univ.erase j, k l j else k i j

/-- The symmetrized rate matrix `S = D^{-1/2} K D^{1/2}` with `D = diag(c*)`, where `K` is
`weiPraterRateMatrix k` and `D^{±1/2} = diag((√c*_i)^{±1})`.

Sources: J. Wei and C. D. Prater, Advances in Catalysis 13 (1962), 203–392,
https://doi.org/10.1016/s0360-0564(08)60289-8. -/
noncomputable def weiPraterSymmetrized {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ)
    (cstar : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (cstar i))⁻¹) * weiPraterRateMatrix k *
    Matrix.diagonal (fun i ↦ Real.sqrt (cstar i))

/-- The weighted inner product `⟨u, w⟩_{D^{-1}} = ∑_i u_i w_i / c*_i`.

Sources: J. Wei and C. D. Prater, Advances in Catalysis 13 (1962), 203–392,
https://doi.org/10.1016/s0360-0564(08)60289-8. -/
noncomputable def weiPraterInner {n : ℕ} (cstar u w : Fin n → ℝ) : ℝ :=
  ∑ i, u i * w i / cstar i

/-- The standing hypotheses of the Wei–Prater theorem for rate constants `k` (with `k i j` the
rate constant of `A_j → A_i`) and a concentration `c*`:
* the off-diagonal rate constants are nonnegative;
* the network is reversible: for `i ≠ j`, `k i j > 0` iff `k j i > 0`;
* the reaction graph on the species (an edge between `i ≠ j` when `k i j > 0` or `k j i > 0`)
  is connected;
* `c*` is strictly positive and satisfies detailed balance `k i j * c*_j = k j i * c*_i` for
  all `i ≠ j`.

Sources: J. Wei and C. D. Prater, Advances in Catalysis 13 (1962), 203–392,
https://doi.org/10.1016/s0360-0564(08)60289-8. -/
def WeiPraterHypotheses {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ) (cstar : Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, i ≠ j → 0 ≤ k i j) ∧
  (∀ i j : Fin n, i ≠ j → (0 < k i j ↔ 0 < k j i)) ∧
  (SimpleGraph.fromRel fun i j : Fin n ↦ 0 < k i j).Connected ∧
  (∀ i : Fin n, 0 < cstar i) ∧
  ∀ i j : Fin n, i ≠ j → k i j * cstar j = k j i * cstar i

/-- Wei–Prater, part (1): under detailed balance the matrix `S = D^{-1/2} K D^{1/2}` is
symmetric, `-S` is positive semidefinite, the kernel of `S` is the line spanned by
`D^{1/2} 1 = (√c*_i)_i`, and the quadratic form of `S` is
`xᵀ S x = -(1/2) ∑_{i ≠ j} k i j c*_j (x_i / √c*_i - x_j / √c*_j)²`.

Sources: J. Wei and C. D. Prater, *The structure and analysis of complex reaction systems*,
Advances in Catalysis 13 (1962), 203–392, https://doi.org/10.1016/s0360-0564(08)60289-8. -/
public theorem_wanted weiPrater_symmetrized_negSemidef {n : ℕ}
    (k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (cstar : Fin (n + 1) → ℝ) :
    WeiPraterHypotheses k cstar →
      (weiPraterSymmetrized k cstar).IsSymm ∧
      (-weiPraterSymmetrized k cstar).PosSemidef ∧
      (∀ x : Fin (n + 1) → ℝ, weiPraterSymmetrized k cstar *ᵥ x = 0 ↔
        ∃ a : ℝ, x = a • fun i ↦ Real.sqrt (cstar i)) ∧
      ∀ x : Fin (n + 1) → ℝ,
        ∑ i, x i * (weiPraterSymmetrized k cstar *ᵥ x) i =
          -(1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
            k i j * cstar j * (x i / Real.sqrt (cstar i) - x j / Real.sqrt (cstar j)) ^ 2

/-- Wei–Prater, parts (2) and (3): under detailed balance, `K c* = 0` and the kernel of the
rate matrix `K` is exactly the line spanned by `c*` (the eigenvalue `0` is simple), and there
are real eigenvalues `0 > λ_1 ≥ ⋯ ≥ λ_n` with eigenvectors `v_1, …, v_n` of `K` that are
orthonormal for `⟨·,·⟩_{D^{-1}}` and orthogonal to `c*` (equivalently `∑_i v_{m,i} = 0`).
Together with `c*` these `n + 1` eigenvectors form a basis, so `K` is diagonalizable with real
spectrum `{0, λ_1, …, λ_n}`. Every solution of `ċ = K c` on `ℝ` is
`c(t) = c_∞ + ∑_m ⟨c(0), v_m⟩_{D^{-1}} e^{λ_m t} v_m` with
`c_∞ = ((∑_i c_i(0)) / ∑_i c*_i) c*`; the total amount `∑_i c_i` is conserved; each line
`{c_∞ + s v_m}` is invariant (straight-line reaction paths); and
`‖c(t) - c_∞‖_{D^{-1}}` is nonincreasing and decays exponentially to `0`.

Sources: J. Wei and C. D. Prater, *The structure and analysis of complex reaction systems*,
Advances in Catalysis 13 (1962), 203–392, https://doi.org/10.1016/s0360-0564(08)60289-8. -/
public theorem_wanted weiPrater_spectral_decomposition_and_relaxation {n : ℕ}
    (k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (cstar : Fin (n + 1) → ℝ) :
    WeiPraterHypotheses k cstar →
      weiPraterRateMatrix k *ᵥ cstar = 0 ∧
      (∀ x : Fin (n + 1) → ℝ, weiPraterRateMatrix k *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • cstar) ∧
      ∃ (lam : Fin n → ℝ) (v : Fin n → Fin (n + 1) → ℝ),
        (∀ m, weiPraterRateMatrix k *ᵥ v m = lam m • v m) ∧
        (∀ m, lam m < 0) ∧
        Antitone lam ∧
        (∀ m m', weiPraterInner cstar (v m) (v m') = if m = m' then 1 else 0) ∧
        (∀ m, weiPraterInner cstar (v m) cstar = 0) ∧
        (∀ m, ∑ i, v m i = 0) ∧
        ∀ c : ℝ → Fin (n + 1) → ℝ,
          (∀ t, HasDerivAt c (weiPraterRateMatrix k *ᵥ c t) t) →
            let cinf : Fin (n + 1) → ℝ := ((∑ i, c 0 i) / ∑ i, cstar i) • cstar
            (∀ t, c t = cinf +
              ∑ m, (weiPraterInner cstar (c 0) (v m) * Real.exp (lam m * t)) • v m) ∧
            (∀ t, ∑ i, c t i = ∑ i, c 0 i) ∧
            (∀ (m : Fin n) (s : ℝ), c 0 = cinf + s • v m →
              ∀ t, ∃ s' : ℝ, c t = cinf + s' • v m) ∧
            Antitone (fun t ↦ Real.sqrt (weiPraterInner cstar (c t - cinf) (c t - cinf))) ∧
            ∃ C μ : ℝ, 0 < μ ∧ ∀ t : ℝ, 0 ≤ t →
              Real.sqrt (weiPraterInner cstar (c t - cinf) (c t - cinf)) ≤
                C * Real.exp (-μ * t)

end WantedExt.Chemistry.StoichiometricKinetics
