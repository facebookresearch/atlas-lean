/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Hölder source sets

For a bounded linear operator `T : H₁ →L[ℂ] H₂` between complex Hilbert spaces, the Hölder
source set `T.holderSourceSet ν E` is the image under `(T† ∘L T) ^ ν` of the vectors of
`(ker T)ᗮ` of norm at most `E`. The power is the real power `CFC.rpow` of the positive operator
`T† ∘L T`, given by the continuous functional calculus.

## Main definitions

* `ContinuousLinearMap.holderSourceSet`: the Hölder source set of order `ν` and radius `E`.

## References

* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer Academic
  Publishers, 1996, Sections 2.3 (pp. 42–48) and 3.2 (pp. 55–62) (not read; unverified),
  <https://doi.org/10.1007/978-94-009-1740-8>.
-/

@[expose] public section

namespace ContinuousLinearMap

open scoped InnerProduct

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Hölder source set.** Let $T : H_1 \to H_2$ be a bounded linear operator between complex
Hilbert spaces, with adjoint $T^*$, and let $\nu$ and $E$ be real numbers. The Hölder source set
of order $\nu$ and radius $E$ is

$$\mathcal{X}_{\nu, E} = \{ x \in H_1 : x = (T^* T)^\nu w \text{ for some }
w \in (\ker T)^\perp \text{ with } \|w\| \le E \},$$

where $(T^* T)^\nu$ is the operator that the continuous functional calculus of the positive
operator $T^* T$ assigns to $t \mapsto t^\nu$ on $[0, \infty)$. The definition allows every real
$\nu$ and $E$: for $E < 0$ the set is empty; for $\nu = 0$ the power is the identity; for
$\nu < 0$ it is the operator that the continuous functional calculus assigns to the function
equal to $t^\nu$ for $t > 0$ and to $0$ at $t = 0$ when that function is continuous on the
spectrum of $T^* T$, and the zero operator otherwise.

Source: H. W. Engl, M. Hanke and A. Neubauer,
[*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Kluwer
Academic Publishers, 1996, Sections 2.3 (pp. 42–48) and 3.2 (pp. 55–62) (not read; unverified). -/
noncomputable def holderSourceSet (T : H₁ →L[ℂ] H₂) (ν E : ℝ) : Set H₁ :=
  ((T† ∘L T) ^ ν) '' ((T.kerᗮ : Set H₁) ∩ Metric.closedBall 0 E)

end ContinuousLinearMap
