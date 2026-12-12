/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.RateMatrixKernel
public import MathlibExt.LinearAlgebra.TransposeSolvable
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A bistable process with a fast internal state

An external variable drifts and diffuses at a rate set by an internal state that jumps quickly
between finitely many values. When the averaged drift is bistable, the external variable stays
near one stable point for a long time and then switches. This module carries the model: the
internal rate matrix with its quasi-steady-state distribution, the drift and diffusion of the
external variable, the WKB symbol and Hamiltonian, the eigenvalue problem with an absorbing
boundary at the unstable point, and the boundary-layer vector there, whose existence and
uniqueness it proves.

## Source

J. Newby and J. Chapman, "Metastable behavior in Markov processes with internal states",
*Journal of Mathematical Biology* 69 (2014), 941–976, doi:10.1007/s00285-013-0723-1; read in
the preprint arXiv:1304.6957v2, whose numbering is used: Section 2 for the coupled process and
Section 3 for the WKB expansion, the Hamiltonian and equations (3.18), (3.21), (3.22) and
(3.30).
-/

@[expose] public section

open Finset Matrix MathlibExt.Biology.Dynamics.SystemsBiology

namespace Domains.Biology.SystemsBiology.MetastableInternalStates

/-- The data of a bistable process with a fast internal state: the internal transition rates
in the column convention of the source, the drift and the diffusion of the external state, the
quasi-steady-state distribution of the internal state, the ratio of the two scales, and the
three fixed points of the averaged drift. -/
structure Model (M : ℕ) where
  /-- The generator of the internal state, in the column convention: `A x` has columns summing
  to zero, so its transpose is a rate matrix. -/
  A : ℝ → Matrix (Fin M) (Fin M) ℝ
  /-- The drift of the external state in each internal state. -/
  v : Fin M → ℝ → ℝ
  /-- The diffusion coefficient of the external state in each internal state. -/
  b : Fin M → ℝ → ℝ
  /-- The quasi-steady-state distribution of the internal state. -/
  ρ : ℝ → Fin M → ℝ
  /-- The ratio of the noise scale to the switching scale: `α_e = κ / ε` while
  `α_i = 1 / ε`. -/
  κ : ℝ
  /-- The lower stable point. -/
  xm : ℝ
  /-- The unstable point between the two stable ones. -/
  xs : ℝ
  /-- The upper stable point. -/
  xp : ℝ

namespace Model

variable {M : ℕ} (m : Model M)

/-- The averaged drift `v̄(x) = ∑_s ρ(s | x) v(s, x)`. -/
noncomputable def avgDrift (x : ℝ) : ℝ := ∑ s : Fin M, m.ρ x s * m.v s x

/-- The hypotheses of the model: the transpose of the generator is an irreducible rate matrix,
the quasi-steady-state distribution is its positive normalized null vector, the diffusion and
the scale ratio are positive, the data are smooth enough for the expansion, and the averaged
drift is bistable with the sign pattern of the source. -/
structure Valid : Prop where
  states : 2 ≤ M
  rate : ∀ x : ℝ, ProbabilityTheory.IsRateMatrix (m.A x)ᵀ
  irreducible : ∀ x : ℝ, IsIrreducible (m.A x)ᵀ
  quasi_pos : ∀ x : ℝ, ∀ s : Fin M, 0 < m.ρ x s
  quasi_sum : ∀ x : ℝ, ∑ s : Fin M, m.ρ x s = 1
  quasi_null : ∀ x : ℝ, ∀ i : Fin M, ∑ j : Fin M, m.A x i j * m.ρ x j = 0
  diffusion : ∀ s : Fin M, ∀ x : ℝ, 0 < m.b s x
  scales : 0 < m.κ
  order : m.xm < m.xs ∧ m.xs < m.xp
  /-- The averaged drift points inward around each stable point and outward from the unstable
  one, the sign pattern of the source after (2.17). -/
  signs : (∀ x < m.xm, 0 < m.avgDrift x) ∧ (∀ x ∈ Set.Ioo m.xm m.xs, m.avgDrift x < 0) ∧
    (∀ x ∈ Set.Ioo m.xs m.xp, 0 < m.avgDrift x) ∧ ∀ x > m.xp, m.avgDrift x < 0
  fixed : m.avgDrift m.xm = 0 ∧ m.avgDrift m.xs = 0 ∧ m.avgDrift m.xp = 0
  stable : deriv m.avgDrift m.xm < 0 ∧ 0 < deriv m.avgDrift m.xs ∧ deriv m.avgDrift m.xp < 0
  /-- The data are smooth enough for the expansion. -/
  regularity : (∀ s : Fin M, ContDiff ℝ 2 (m.b s)) ∧ (∀ s : Fin M, ContDiff ℝ 1 (m.v s)) ∧
    ∀ i j : Fin M, ContDiff ℝ 1 fun x => m.A x i j

/-- The symbol `h(s, x, p) = p v(s, x) + p² b(s, x)/(2κ)` of the source's (3.18), with the
diffusion scaled as the generator scales it. -/
noncomputable def hSymbol (s : Fin M) (x p : ℝ) : ℝ :=
  p * m.v s x + p ^ 2 * (m.b s x / (2 * m.κ))

/-- The Hamiltonian `H(x, p) = det(A(x) + diag h(·, x, p))`. -/
noncomputable def hamiltonian (x p : ℝ) : ℝ :=
  (m.A x + Matrix.diagonal fun s => m.hSymbol s x p).det

/-- The vector `[A(x) + diag h(·, x, p)] ŵ(x)` of the source's (3.22). -/
noncomputable def hVector (w : ℝ → Fin M → ℝ) (x p : ℝ) (i : Fin M) : ℝ :=
  ∑ j : Fin M, (m.A x + Matrix.diagonal fun s => m.hSymbol s x p) i j * w x j

/-- The boundary-layer vector at the unstable point: a solution of `A(x*)ᵀ ζ = v(·, x*)`. -/
def IsBoundaryLayerVector (ζ : Fin M → ℝ) : Prop :=
  ∀ s : Fin M, ∑ i : Fin M, m.A m.xs i s * ζ i = m.v s m.xs

/-- The constant `B = ∑_s ρ(s | x*) (b(s, x*)/(2κ) - v(s, x*) ζ(s))` of the prefactor. -/
noncomputable def bConst (ζ : Fin M → ℝ) : ℝ :=
  ∑ s : Fin M, m.ρ m.xs s * (m.b s m.xs / (2 * m.κ) - m.v s m.xs * ζ s)

/-- The kernel of the generator is spanned by the quasi-steady-state distribution: this is the
irreducibility of the chain, read through the matrix-tree weights. -/
theorem eq_smul_quasi_of_mulVec_eq_zero (hm : m.Valid) (x : ℝ) {w : Fin M → ℝ}
    (hw : ∀ i : Fin M, ∑ j : Fin M, m.A x i j * w j = 0) :
    ∃ c : ℝ, ∀ s : Fin M, w s = c * m.ρ x s := by
  classical
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hm.states
  have hM : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hvec : ∀ u : Fin M → ℝ, (∀ i : Fin M, ∑ j : Fin M, m.A x i j * u j = 0) →
      u ᵥ* (m.A x)ᵀ = 0 := by
    intro u hu
    funext i
    simpa [Matrix.vecMul, dotProduct, mul_comm] using hu i
  obtain ⟨a, ha⟩ := eq_smul_treeWeight_of_vecMul_eq_zero (hm.rate x) (hm.irreducible x)
    (hvec w hw)
  obtain ⟨d, hd⟩ := eq_smul_treeWeight_of_vecMul_eq_zero (hm.rate x) (hm.irreducible x)
    (hvec (m.ρ x) (hm.quasi_null x))
  have hdpos : d ≠ 0 := by
    intro h
    have hz : m.ρ x ⟨0, hM0⟩ = d * treeWeight (m.A x)ᵀ ⟨0, hM0⟩ := by
      simpa using congrFun hd ⟨0, hM0⟩
    rw [h, zero_mul] at hz
    exact absurd hz (ne_of_gt (hm.quasi_pos x ⟨0, hM0⟩))
  refine ⟨a / d, fun s => ?_⟩
  have h1 : w s = a * treeWeight (m.A x)ᵀ s := by simpa using congrFun ha s
  have h2 : m.ρ x s = d * treeWeight (m.A x)ᵀ s := by simpa using congrFun hd s
  rw [h1, h2]
  field_simp

end Model

end Domains.Biology.SystemsBiology.MetastableInternalStates
