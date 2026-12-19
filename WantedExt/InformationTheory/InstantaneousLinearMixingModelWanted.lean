/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# The instantaneous linear mixing model and ICA equivalence

The noiseless instantaneous linear mixing model of independent component analysis: an observed
vector `X = A S` in `ℝ^d` is an invertible linear transformation of `d` mutually independent
sources with mean zero and variance one. Two invertible mixing matrices are ICA-equivalent when
they differ by a permutation and an invertible diagonal scaling on the right. The file states that
the sources have identity covariance, that unit variance reduces the scaling to signs, and that
the permutation and scaling ambiguities preserve the independence of the sources.

## References

* P. Comon, "Independent component analysis, A new concept?", Signal Processing 36(3), 287–314
  (1994), §1.1 and §1.5, https://doi.org/10.1016/0165-1684(94)90029-9.
* A. Hyvärinen, J. Karhunen and E. Oja, Independent Component Analysis, Wiley (2001), §7.2,
  https://doi.org/10.1002/0471221317.
-/

@[expose] public section

noncomputable section

namespace WantedExt.InformationTheory.InstantaneousLinearMixingModelWanted

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Normalized sources: the coordinates `S₁, …, S_d` of a random vector `S : Ω → ℝ^d` are mutually
independent real random variables under `P`, each square-integrable with mean `0` and variance `1`.

Source: A. Hyvärinen, J. Karhunen and E. Oja, Independent Component Analysis, Wiley (2001), §7.2.2
(restriction 1), p. 152, §7.2.3 (unit variance) and §7.2.4 (zero mean), p. 154,
https://doi.org/10.1002/0471221317; P. Comon, "Independent component analysis, A new concept?",
Signal Processing 36(3), 287–314 (1994), §1.1, (1.1a), p. 288,
https://doi.org/10.1016/0165-1684(94)90029-9. -/
structure IsNormalizedSources {d : ℕ} (P : Measure Ω) (S : Ω → Fin d → ℝ) : Prop where
  iIndepFun_coord : iIndepFun (fun j ω => S ω j) P
  memLp_two : ∀ j, MemLp (fun ω => S ω j) 2 P
  integral_eq_zero : ∀ j, ∫ ω, S ω j ∂P = 0
  variance_eq_one : ∀ j, variance (fun ω => S ω j) P = 1

/-- An instantaneous linear mixing model with `d ≥ 2` channels on a probability space `(Ω, P)`:
normalized sources `S : Ω → ℝ^d` (mutually independent coordinates, each square-integrable with
mean `0` and variance `1`) and an invertible mixing matrix `A ∈ GL(d, ℝ)`. Comon and
Hyvärinen–Karhunen–Oja do not require `d ≥ 2`.

Source: A. Hyvärinen, J. Karhunen and E. Oja, Independent Component Analysis, Wiley (2001),
§7.2.1, (7.5), p. 152, and §7.2.2–§7.2.4, pp. 152–154, https://doi.org/10.1002/0471221317;
P. Comon, "Independent component analysis, A new concept?", Signal Processing 36(3), 287–314
(1994), §1.1, (1.1a)–(1.1b), p. 288, https://doi.org/10.1016/0165-1684(94)90029-9. -/
structure InstantaneousLinearMixingModel (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ) where
  two_le : 2 ≤ d
  sources : Ω → Fin d → ℝ
  mixing : GeneralLinearGroup (Fin d) ℝ
  isNormalizedSources : IsNormalizedSources P sources

namespace InstantaneousLinearMixingModel

variable {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The observed vector `X = A S` of an instantaneous linear mixing model, `X(ω) = A S(ω)`.

Source: A. Hyvärinen, J. Karhunen and E. Oja, Independent Component Analysis, Wiley (2001),
§7.2.1, (7.5), p. 152, https://doi.org/10.1002/0471221317. -/
def observation (M : InstantaneousLinearMixingModel P d) : Ω → Fin d → ℝ :=
  fun ω => (M.mixing : Matrix (Fin d) (Fin d) ℝ) *ᵥ M.sources ω

/-- The true demixing matrix `W = A⁻¹` of an instantaneous linear mixing model.

Source: A. Hyvärinen, J. Karhunen and E. Oja, Independent Component Analysis, Wiley (2001),
§7.2.2 (restriction 3), (7.8), p. 153, https://doi.org/10.1002/0471221317. -/
def demixingMatrix (M : InstantaneousLinearMixingModel P d) : GeneralLinearGroup (Fin d) ℝ :=
  M.mixing⁻¹

end InstantaneousLinearMixingModel

/-- Two invertible matrices `A, B ∈ GL(d, ℝ)` are ICA-equivalent if `B = A P Λ` for a permutation
matrix `P` and an invertible diagonal matrix `Λ = diag(c₁, …, c_d)`, `c_j ≠ 0`. Here `P` is
Mathlib's permutation matrix of a permutation `σ` of `{1, …, d}`, with entry `1` at `(i, σ i)`
and `0` elsewhere. Comon writes the scaling before the permutation, `F' = F Λ D P`.

Source: P. Comon, "Independent component analysis, A new concept?", Signal Processing 36(3),
287–314 (1994), §1.5, Property 2, p. 291, https://doi.org/10.1016/0165-1684(94)90029-9;
A. Hyvärinen, J. Karhunen and E. Oja, Independent Component Analysis, Wiley (2001), §7.2.3,
p. 154, https://doi.org/10.1002/0471221317. -/
def IsICAEquivalent {d : ℕ} (A B : GeneralLinearGroup (Fin d) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (c : Fin d → ℝ), (∀ j, c j ≠ 0) ∧
    (B : Matrix (Fin d) (Fin d) ℝ) = (A : Matrix (Fin d) (Fin d) ℝ) * σ.permMatrix ℝ * diagonal c

namespace InstantaneousLinearMixingModel

variable {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The sources of an instantaneous linear mixing model have identity covariance,
`Cov(S) = I_d`: `Cov(S_i, S_j)` is `1` for `i = j` and `0` otherwise.

Source: A. Hyvärinen, J. Karhunen and E. Oja, Independent Component Analysis, Wiley (2001),
§7.2.3–§7.2.4, p. 154, and §7.4.2, (7.24), p. 160, where `E{ssᵀ} = I` is used,
https://doi.org/10.1002/0471221317. -/
theorem_wanted covariance_sources_eq (M : InstantaneousLinearMixingModel P d) (i j : Fin d) :
    covariance (fun ω => M.sources ω i) (fun ω => M.sources ω j) P = if i = j then 1 else 0

/-- Unit variance reduces the scaling ambiguity to signs: if two instantaneous linear mixing models
with mixing matrices `A` and `B` and normalized sources `S` and `S'` give the same observed vector,
`A S = B S'`, and `B = A P Λ` for a permutation matrix `P` and `Λ = diag(c₁, …, c_d)` with all
`c_j ≠ 0`, then `|c_j| = 1` for every `j`.

Source: A. Hyvärinen, J. Karhunen and E. Oja, Independent Component Analysis, Wiley (2001),
§7.2.3, p. 154 ("this still leaves the ambiguity of the sign"),
https://doi.org/10.1002/0471221317. -/
theorem_wanted abs_eq_one_of_observation_eq (M M' : InstantaneousLinearMixingModel P d)
    (hX : M.observation = M'.observation) {σ : Equiv.Perm (Fin d)} {c : Fin d → ℝ}
    (hc : ∀ j, c j ≠ 0)
    (hB : (M'.mixing : Matrix (Fin d) (Fin d) ℝ) =
      (M.mixing : Matrix (Fin d) (Fin d) ℝ) * σ.permMatrix ℝ * diagonal c) (j : Fin d) :
    |c j| = 1

/-- The permutation and scaling ambiguities are intrinsic: for an instantaneous linear mixing model
with mixing matrix `A` and sources `S`, a permutation matrix `P` and `Λ = diag(c₁, …, c_d)` with
all `c_j ≠ 0`, the observed vector is `X = (A P Λ)(Λ⁻¹ Pᵀ S)`, and the coordinates of the
rescaled, permuted sources `Λ⁻¹ Pᵀ S` are mutually independent.

Source: P. Comon, "Independent component analysis, A new concept?", Signal Processing 36(3),
287–314 (1994), §1.5, before Property 2, p. 291, https://doi.org/10.1016/0165-1684(94)90029-9;
A. Hyvärinen, J. Karhunen and E. Oja, Independent Component Analysis, Wiley (2001), §7.2.3,
(7.9), p. 154, https://doi.org/10.1002/0471221317. -/
theorem_wanted observation_eq_mulVec_and_iIndepFun (M : InstantaneousLinearMixingModel P d)
    (σ : Equiv.Perm (Fin d)) {c : Fin d → ℝ} (hc : ∀ j, c j ≠ 0) :
    (∀ ω, M.observation ω =
      ((M.mixing : Matrix (Fin d) (Fin d) ℝ) * σ.permMatrix ℝ * diagonal c) *ᵥ
        ((diagonal c⁻¹ * (σ.permMatrix ℝ)ᵀ) *ᵥ M.sources ω)) ∧
      iIndepFun (fun j ω => ((diagonal c⁻¹ * (σ.permMatrix ℝ)ᵀ) *ᵥ M.sources ω) j) P

end InstantaneousLinearMixingModel

end WantedExt.InformationTheory.InstantaneousLinearMixingModelWanted
