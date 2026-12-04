/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Quantum.FiniteState
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-! # Optimal shot allocation for Hamiltonian averaging -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.QuantumInformation

/-- Optimal shot allocation for Hamiltonian averaging.

Let `w : Fin L → ℝ` be real weights and `H : Fin L → Matrix (Fin n) (Fin n) ℂ` Hermitian
observables with `H l ^ 2 = 1` (for example Pauli strings), fix a normalized state `ψ`, and
write `σ l = √(1 - ⟨H l⟩ ^ 2)` for the single-shot standard deviation of measuring `H l`,
where `⟨H l⟩` is `Quantum.FiniteState.expectationValue` (so `σ l ≥ 0` by definition of the
square root). Let `I = {l : w l * σ l ≠ 0}` be nonempty and `ε > 0`.

Each `⟨H l⟩` is estimated by the mean of `Mz l > 0` independent shots: the outcomes
`X l j` take values in `{1, -1}`, have mean `⟨H l⟩` and variance `σ l ^ 2`, and all shots
are mutually independent. Then the weighted estimator `∑ l, w l * X̄ l` of `⟨H⟩` has
variance `∑ l ∈ I, w l ^ 2 * σ l ^ 2 / Mz l` (terms outside `I` contribute nothing).
A term with `w l ≠ 0` and `σ l = 0` has deterministic outcomes: a single shot equals
`⟨H l⟩` almost surely, hence determines the weighted contribution `w l * ⟨H l⟩`;
such terms are excluded from the variance-driven count `I`.

Over real shot counts `M l > 0` for `l ∈ I`, the least total number of shots with
estimator variance `∑ l ∈ I, w l ^ 2 * σ l ^ 2 / M l` at most `ε ^ 2` is
`(∑ l ∈ I, |w l| * σ l) ^ 2 / ε ^ 2`, which is at most `Λ ^ 2 / ε ^ 2` for
`Λ = ∑ l, |w l|`; it is attained exactly at
`M⋆ l = |w l| * σ l * (∑ k ∈ I, |w k| * σ k) / ε ^ 2`. Integer shot counts reach the
target with at most `|I|` extra shots.

Sources: N. C. Rubin, R. Babbush and J. McClean, Application of fermionic marginal
constraints to hybrid quantum algorithms, New J. Phys. 20 (2018),
https://doi.org/10.1088/1367-2630/aab919 (numbers from arXiv:1801.03524v2, §IV.A,
Eqs. (42)-(49), https://arxiv.org/abs/1801.03524v2); Y. Cao et al., Quantum Chemistry in
the Age of Quantum Computing, Chem. Rev. 119 (2019) 10856-10915,
https://doi.org/10.1021/acs.chemrev.8b00803 (numbers from arXiv:1812.09976v2, §5.1.2,
Eqs. (70)-(73), https://arxiv.org/abs/1812.09976v2). -/
public theorem_wanted optimal_shot_allocation {n L : ℕ}
    (w : Fin L → ℝ) (H : Fin L → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ l, (H l).IsHermitian) (hsq : ∀ l, H l * H l = 1)
    (ψ : EuclideanSpace ℂ (Fin n))
    (hψ : Quantum.FiniteState.IsNormalized ψ)
    (ε : ℝ) (hε : 0 < ε) :
    let σ : Fin L → ℝ :=
      fun l => Real.sqrt (1 - (Quantum.FiniteState.expectationValue (H l) ψ) ^ 2)
    let I : Finset (Fin L) := Finset.univ.filter (fun l => w l * σ l ≠ 0)
    let Λ : ℝ := ∑ l, |w l|
    let S : ℝ := ∑ l ∈ I, |w l| * σ l
    let opt : ℝ := S ^ 2 / ε ^ 2
    let Mstar : Fin L → ℝ := fun l => |w l| * σ l * S / ε ^ 2
    I.Nonempty →
      (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Mz : Fin L → ℕ) (hMz : ∀ l, 0 < Mz l)
        (X : (l : Fin L) → Fin (Mz l) → Ω → ℝ)
        (hmem : ∀ (l : Fin L) (j : Fin (Mz l)), MemLp (X l j) 2 P)
        (hmean : ∀ (l : Fin L) (j : Fin (Mz l)),
          ∫ ω, X l j ω ∂P = Quantum.FiniteState.expectationValue (H l) ψ)
        (hvar : ∀ (l : Fin L) (j : Fin (Mz l)), variance (X l j) P = σ l ^ 2)
        (hout : ∀ (l : Fin L) (j : Fin (Mz l)),
          ∀ᵐ ω ∂P, X l j ω = 1 ∨ X l j ω = -1)
        (hindep : iIndepFun (fun i : Σ l : Fin L, Fin (Mz l) => X i.1 i.2) P),
        variance (fun ω => ∑ l, w l * ((∑ j, X l j ω) / (Mz l : ℝ))) P
          = ∑ l ∈ I, w l ^ 2 * σ l ^ 2 / (Mz l : ℝ) ∧
        ∀ (l : Fin L), w l ≠ 0 → σ l = 0 → ∀ j : Fin (Mz l),
          (∀ᵐ ω ∂P, X l j ω = Quantum.FiniteState.expectationValue (H l) ψ) ∧
          (∀ᵐ ω ∂P, w l * X l j ω
            = w l * Quantum.FiniteState.expectationValue (H l) ψ)) ∧
      IsLeast
        {T : ℝ | ∃ M : Fin L → ℝ, (∀ l ∈ I, 0 < M l) ∧
          ∑ l ∈ I, (w l ^ 2 * σ l ^ 2 / M l) ≤ ε ^ 2 ∧ T = ∑ l ∈ I, M l} opt ∧
      opt ≤ Λ ^ 2 / ε ^ 2 ∧
      (∀ l ∈ I, 0 < Mstar l) ∧
      ∑ l ∈ I, (w l ^ 2 * σ l ^ 2 / Mstar l) ≤ ε ^ 2 ∧
      ∑ l ∈ I, Mstar l = opt ∧
      (∀ M : Fin L → ℝ, (∀ l ∈ I, 0 < M l) →
        ∑ l ∈ I, (w l ^ 2 * σ l ^ 2 / M l) ≤ ε ^ 2 →
        ∑ l ∈ I, M l = opt → ∀ l ∈ I, M l = Mstar l) ∧
      ∃ Mz : Fin L → ℕ, (∀ l ∈ I, 0 < Mz l) ∧
        ∑ l ∈ I, (w l ^ 2 * σ l ^ 2 / (Mz l : ℝ)) ≤ ε ^ 2 ∧
        ∑ l ∈ I, (Mz l : ℝ) ≤ opt + (I.card : ℝ)

end WantedExt.QuantumInformation
