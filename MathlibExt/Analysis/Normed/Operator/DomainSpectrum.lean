/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The spectra of an operator with a domain

An unbounded operator is given here by a linear map `A` on a normed space together with a
submodule `D`, its domain: only the values of `A` on `D` matter. Its resolvent set, spectrum,
point spectrum and essential spectrum are defined from `λ - A` read on `D`.

## Main definitions

* `shiftOnDomain D A lam`: the map `λ - A` restricted to the domain.
* `resolventSetOf D A`, `spectrumOf D A`: the `λ` for which `λ - A` has a bounded two-sided
  inverse, and their complement.
* `pointSpectrumOf D A`: the eigenvalues with an eigenvector in the domain.
* `essentialSpectrumOf D A`: the `λ` at which `λ - A`, read on the domain, is not Fredholm —
  finite-dimensional kernel, closed range, finite-dimensional cokernel. This is the Fredholm
  convention; other texts use a semi-Fredholm one, which can be strictly smaller.
-/

@[expose] public section

namespace MathlibExt.Analysis.DomainSpectrum

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The operator `λ - A` read on the domain `D`. -/
noncomputable def shiftOnDomain (D : Submodule 𝕜 H) (A : H →ₗ[𝕜] H) (lam : 𝕜) : D →ₗ[𝕜] H :=
  (lam • (LinearMap.id : H →ₗ[𝕜] H) - A).comp D.subtype

/-- The resolvent set of `A` with domain `D`: the `λ` for which `λ - A` has a bounded two-sided
inverse from `H` onto `D`. -/
def resolventSetOf (D : Submodule 𝕜 H) (A : H →ₗ[𝕜] H) : Set 𝕜 :=
  {lam | ∃ R : H →L[𝕜] H, (∀ x, R x ∈ D) ∧ (∀ x, lam • R x - A (R x) = x) ∧
    ∀ x ∈ D, R (lam • x - A x) = x}

/-- The spectrum of `A` with domain `D`. -/
def spectrumOf (D : Submodule 𝕜 H) (A : H →ₗ[𝕜] H) : Set 𝕜 :=
  (resolventSetOf D A)ᶜ

/-- The point spectrum of `A` with domain `D`: the eigenvalues with an eigenvector in the
domain. -/
def pointSpectrumOf (D : Submodule 𝕜 H) (A : H →ₗ[𝕜] H) : Set 𝕜 :=
  {lam | ∃ x ∈ D, x ≠ 0 ∧ A x = lam • x}

/-- The essential spectrum of `A` with domain `D`, in the Fredholm convention: the `λ` at which
`λ - A`, read on the domain, has an infinite-dimensional kernel, a range that is not closed, or
an infinite-dimensional cokernel. -/
def essentialSpectrumOf (D : Submodule 𝕜 H) (A : H →ₗ[𝕜] H) : Set 𝕜 :=
  {lam | ¬ (FiniteDimensional 𝕜 (LinearMap.ker (shiftOnDomain D A lam)) ∧
    IsClosed (LinearMap.range (shiftOnDomain D A lam) : Set H) ∧
    FiniteDimensional 𝕜 (H ⧸ LinearMap.range (shiftOnDomain D A lam)))}

end MathlibExt.Analysis.DomainSpectrum
