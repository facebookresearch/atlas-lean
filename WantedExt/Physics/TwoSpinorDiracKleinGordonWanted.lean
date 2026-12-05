/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Two-spinor form of the Dirac equation -/

open Matrix

namespace WantedExt.Physics

/-- First partial derivative of a complex field `φ` on Minkowski space `Fin 4 → ℝ` along
coordinate `i`, as the one-dimensional derivative of `φ` restricted to the coordinate line
through `x`. -/
public noncomputable def firstPartial (i : Fin 4) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun s => φ (Function.update x i s)) (x i)

/-- Second partial derivative of a complex field `φ` on Minkowski space `Fin 4 → ℝ` along
coordinate `i`, as the iterated one-dimensional derivative of `φ` restricted to the coordinate
line through `x`. -/
public noncomputable def secondPartial (i : Fin 4) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun t => deriv (fun s => φ (Function.update x i s)) t) (x i)

/-- The d'Alembertian `□ = ∂₀² - ∂₁² - ∂₂² - ∂₃²` on Minkowski space `Fin 4 → ℝ`, with
coordinate `0` as time, encoding the signature `(+, -, -, -)`. -/
public noncomputable def dalambertian (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => secondPartial 0 φ x - secondPartial 1 φ x - secondPartial 2 φ x - secondPartial 3 φ x

/-- The identity matrix followed by the three Pauli matrices, `σ₀ = I` and
`σ₁, σ₂, σ₃` the Pauli matrices, as the unnormalized spinor symbols. -/
public noncomputable def pauliMatrix4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The normalized Infeld–van der Waerden symbols `σₐ/√2`, so that the spinor derivatives
built from them satisfy `∇_{AA'} ∇^{BA'} = ½ δ_A{}^B □` and
`∇^{AB'} ∇_{AA'} = ½ δ_{A'}{}^{B'} □`. -/
public noncomputable def sigmaSymbol (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliMatrix4 a

/-- The spinor metric `ε^{AB} = ε^{A'B'}`, used to raise spinor indices. -/
public noncomputable def spinorEpsilon : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- The lowered spinor coordinate derivative `∇_{AA'} = σ_{AA'}^a ∂ₐ` applied to a scalar
field, with the normalized symbols `sigmaSymbol`. -/
public noncomputable def nablaDown (A A' : Fin 2) (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => ∑ a : Fin 4, sigmaSymbol a A A' * firstPartial a φ x

/-- The raised spinor coordinate derivative `∇^{AA'} = ε^{AB} ε^{A'B'} ∇_{BB'}` applied to a
scalar field. -/
public noncomputable def nablaUp (A A' : Fin 2) (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => ∑ B : Fin 2, ∑ B' : Fin 2,
    spinorEpsilon A B * spinorEpsilon A' B' * nablaDown B B' φ x

/-- The Dirac operator `∇^{AA'} α_A` contracting the unprimed index of a two-component
spinor field. -/
public noncomputable def diracUp (α : Fin 2 → (Fin 4 → ℝ) → ℂ) : Fin 2 → (Fin 4 → ℝ) → ℂ :=
  fun A' x => ∑ A : Fin 2, nablaUp A A' (α A) x

/-- The Dirac operator `∇_{AA'} β^{A'}` contracting the primed index of a two-component
spinor field. -/
public noncomputable def diracDown (β : Fin 2 → (Fin 4 → ℝ) → ℂ) : Fin 2 → (Fin 4 → ℝ) → ℂ :=
  fun A x => ∑ A' : Fin 2, nablaDown A A' (β A') x

/-- If two-component spinor fields satisfy the Dirac equations
`∇^{AA'} α_A = μ β^{A'}` and `∇_{AA'} β^{A'} = -μ α_A` in flat spacetime, then each
component satisfies the Klein–Gordon equation with mass `m = √2 μ`.

Minkowski space is `Fin 4 → ℝ` with coordinate `0` as time, of signature `(+, -, -, -)`.
`diracUp` is the spinor derivative contracting the unprimed index (`∇^{AA'}`) and `diracDown`
the one contracting the primed index (`∇_{AA'}`); both index spaces are `Fin 2`. They are the
normalized sigma-matrix contractions of the coordinate derivatives: the symbols are
`σₐ/√2` with `σ₀ = I` and `σ₁, σ₂, σ₃` the Pauli matrices, and index raising uses the
spinor metric, so that `∇_{AA'} ∇^{BA'} = ½ δ_A{}^B □` and
`∇^{AB'} ∇_{AA'} = ½ δ_{A'}{}^{B'} □`. The operators are plain functions on fields, with no
linearity claimed outside the `C^2` fields of the hypotheses. The Dirac equations then give
`(□ + 2μ²) α_A = 0` and `(□ + 2μ²) β^{A'} = 0`, hence with `m = √2 μ` both satisfy
`(□ + m²) φ = 0`.

Sources: R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1*, Cambridge University
Press, 1984, Chapter 4. R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*,
Cambridge University Press, 1986. H. K. Dreiner, H. E. Haber and S. P. Martin, "Two-component
spinor techniques and Feynman rules for quantum field theory and supersymmetry", Physics
Reports 494 (2010), 1–196, Section 3.2, eq. (3.2.18), and Section 3.1. -/
public theorem_wanted two_spinor_dirac_klein_gordon
    (μ : ℝ) (hμ : 0 < μ)
    (α β : Fin 2 → (Fin 4 → ℝ) → ℂ)
    (hα : ∀ A, ContDiff ℝ 2 (α A))
    (hβ : ∀ A', ContDiff ℝ 2 (β A'))
    (hDirac1 : diracUp α = (μ : ℂ) • β)
    (hDirac2 : diracDown β = (-(μ : ℂ)) • α) :
    (∀ A, dalambertian (α A) + (2 * (μ : ℂ) ^ 2) • (α A) = 0) ∧
    (∀ A', dalambertian (β A') + (2 * (μ : ℂ) ^ 2) • (β A') = 0) ∧
    ∀ m : ℝ, m = Real.sqrt 2 * μ →
      (∀ A, dalambertian (α A) + (m : ℂ) ^ 2 • (α A) = 0) ∧
      (∀ A', dalambertian (β A') + (m : ℂ) ^ 2 • (β A') = 0)

end WantedExt.Physics
