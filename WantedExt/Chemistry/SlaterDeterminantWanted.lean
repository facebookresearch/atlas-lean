/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Slater determinant -/

@[expose] public section

namespace WantedExt.Chemistry

open MeasureTheory

/-- One-electron spin-coordinate space `X = ℝ³ × {↑, ↓}`: position in
`EuclideanSpace ℝ (Fin 3)` and spin-1/2 in `Fin 2` (`0 = ↑`, `1 = ↓`). -/
abbrev ElectronCoord := EuclideanSpace ℝ (Fin 3) × Fin 2

/-- Product of Lebesgue measure on position (`volume`) and counting measure on spin. -/
noncomputable def slaterMeasure : Measure ElectronCoord :=
  volume.prod Measure.count

/-- Product measure `μ^{⊗ N}` on `N` electron coordinates. -/
noncomputable def slaterPiMeasure (N : ℕ) : Measure (Fin N → ElectronCoord) :=
  Measure.pi fun _ : Fin N => slaterMeasure

/-- **Slater determinant.** Let `N ≥ 1` and let `X = ℝ³ × {↑, ↓}` with `μ` the product of
Lebesgue measure on position and counting measure on spin. For ordered complex spin-orbitals
`φ₁, …, φ_N ∈ L²(X, μ; ℂ)`, the Slater determinant is the class `Φ_φ ∈ L²(X^N, μ^{⊗ N}; ℂ)`
represented by `Φ_φ(x₁, …, x_N) = (1 / √(N!)) det[φᵢ(xⱼ)]`, with orbital index `i` on rows
and electron-coordinate index `j` on columns. The factor `1 / √(N!)` is part of the definition.
The formula holds almost everywhere for every choice of measurable representatives of the
orbitals. No orthogonality or normalization of the orbitals is assumed.

Sources: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory* (Springer, 2023),
https://doi.org/10.1007/978-3-031-22340-2_3, arXiv:1912.10424v4, “Notation,” pp. 2–3 and §2.4,
Eq. (19); E. R. Cohen et al., *Quantities, Units and Symbols in Physical Chemistry* (IUPAC
Green Book), 3rd ed., RSC, 2007, https://doi.org/10.1039/9781847557889, §2.4, pp. 18–20;
Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, *Chemical Reviews* 119
(2019), 10856–10915, https://doi.org/10.1021/acs.chemrev.8b00803, arXiv:1812.09976v2. -/
public def_wanted slaterDeterminant (N : ℕ) [NeZero N]
    (φ : Fin N → Lp ℂ 2 slaterMeasure) :
    { Φ : Lp ℂ 2 (slaterPiMeasure N) //
      ∀ ψ : Fin N → ElectronCoord → ℂ,
        (∀ i, Measurable (ψ i)) →
        (∀ i, ∀ᵐ t ∂slaterMeasure, ψ i t = φ i t) →
        ∀ᵐ x ∂(slaterPiMeasure N),
          Φ x = ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
            Matrix.det (fun i j => ψ i (x j)) }

end WantedExt.Chemistry
