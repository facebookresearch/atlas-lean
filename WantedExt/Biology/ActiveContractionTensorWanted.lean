/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Determinant

/-! # Active contraction tensor of smooth muscle -/

@[expose] public section

namespace WantedExt.Biology.ActiveContractionTensorWanted

/-- In the smooth-muscle model of Stålhand, Klarbring and Holzapfel, let
`F = Fe.comp Fa` be the multiplicative elastic–active decomposition. The reference
fibre basis `b` is indexed by `Fin 3`: indices `0`, `1`, `2` correspond to
Π₁, Π₂, Π₃. Its first two vectors are parallel to the two collagen families,
and its third lies outside their plane. The basis assumption makes explicit the
linear independence needed for the source's dual basis; no orthogonality is assumed.

If `Fa` preserves these fibre directions with stretches `stretch`, with
`stretch 0 = stretch 1 = lambdaA > 0`, then it is the sum of the three rank-one fibre operators.
Incompressibility `det F = det Fe = 1` implies `det Fa = 1` and
`stretch 2 = lambdaA ^ (-2 : ℤ)`, giving the refined active contraction tensor.
Here `b.dualBasis i` is the covector Πⁱ, its evaluation is the source's
Πⁱ · Πⱼ pairing, and `(b.dualBasis i).smulRight (b i)` represents
Πᵢ ⊗ Πⁱ, acting on `x` as `(b.dualBasis i x) • b i`.

Source: J. Stålhand, A. Klarbring and G. A. Holzapfel,
"A mechanochemical 3D continuum model for smooth muscle contraction under finite strains",
Journal of Theoretical Biology 268 (2011), 120–130,
https://doi.org/10.1016/j.jtbi.2010.10.008. Numbering follows the accepted
manuscript, HAL hal-00642436, Section 2.2, pp. 9–11, decomposition (3)
and equations (4)–(9). Positivity of `lambdaA` is the page's condition. -/
theorem_wanted active_contraction_tensor
    (V : Type*) [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 3) ℝ V) (collagen : Fin 2 → V)
    (h_collagen : ∀ i : Fin 2, ∃ t : ℝ, t ≠ 0 ∧ b i.castSucc = t • collagen i)
    (h_transverse : b 2 ∉ Submodule.span ℝ ({b 0, b 1} : Set V))
    (F Fe Fa : V →ₗ[ℝ] V) (stretch : Fin 3 → ℝ) (lambdaA : ℝ)
    (h_decomposition : F = Fe.comp Fa)
    (h_directions : ∀ i : Fin 3, Fa (b i) = stretch i • b i)
    (h_stretch₁ : stretch 0 = lambdaA) (h_stretch₂ : stretch 1 = lambdaA) (h_positive : 0 < lambdaA)
    (h_incompressible : LinearMap.det F = 1)
    (h_elastic_incompressible : LinearMap.det Fe = 1) :
    (∀ i j : Fin 3, b.dualBasis i (b j) = if i = j then 1 else 0) ∧
    Fa = stretch 0 • (b.dualBasis 0).smulRight (b 0) +
      stretch 1 • (b.dualBasis 1).smulRight (b 1) +
      stretch 2 • (b.dualBasis 2).smulRight (b 2) ∧
    LinearMap.det Fa = 1 ∧
    stretch 2 = lambdaA ^ (-2 : ℤ) ∧
    Fa = lambdaA • (b.dualBasis 0).smulRight (b 0) +
      lambdaA • (b.dualBasis 1).smulRight (b 1) +
      (lambdaA ^ (-2 : ℤ)) • (b.dualBasis 2).smulRight (b 2)

end WantedExt.Biology.ActiveContractionTensorWanted
