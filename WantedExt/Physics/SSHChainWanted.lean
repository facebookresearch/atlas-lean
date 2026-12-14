/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Physics.QuantumMechanics.SSHChain
public import WantedExt.Physics.TightBindingDispersionWanted

/-!
# Fourier form of the infinite Su–Schrieffer–Heeger chain

## References

* [Asbóth, Oroszlány and Pályi, *A short course on topological insulators*
  (§1.2, Eqs. (1.6), (1.8)–(1.14), pp. 3–4)][asboth2016topological].
-/

public section

namespace Domains.Physics.QuantumMechanics.SSHChain

open Matrix MeasureTheory WithLp WantedExt.Physics.TightBindingDispersion
open scoped lp

/-- **Bloch representation of the infinite SSH Hamiltonian.** For site spacing `a > 0` and real
parameters `ε₀`, `t₁`, `t₂`, the transform in the cell index, with Fourier basis images
`δ_(n,i) ↦ exp(-i k n (2a)) e_i`, is unitary from `ℓ²(ℤ; ℂ²)` to vector-valued `L²` on the folded
Brillouin zone `[-π/(2a), π/(2a)]` with measure `(a/π) dk`. It conjugates `hamiltonian ε₀ t₁ t₂`
to multiplication by `blochMatrix a ε₀ t₁ t₂`; that multiplier acts pointwise almost everywhere
on `L²` representatives. The finite periodic wave numbers of the source are not imposed on the
integer-indexed chain, which has no boundary sites.

Source: [Asbóth, Oroszlány and Pályi, *A short course on topological insulators*
(§1.2, Eqs. (1.6), (1.8)–(1.14), pp. 3–4)][asboth2016topological].
The unitary statement on `ℓ²(ℤ; ℂ²)` is the infinite-bulk reading, not the finite-ring assertion
in the source. -/
theorem_wanted hamiltonian_fourier (a ε₀ t₁ t₂ : ℝ) (ha : 0 < a) :
    let μ := brillouinZoneMeasure (2 * a)
    let Momentum := MeasureTheory.Lp (EuclideanSpace ℂ (Fin 2)) 2 μ
    ∃ Fourier : State ≃ₗᵢ[ℂ] Momentum,
      (∀ (n : ℤ) (i : Fin 2),
        ⇑(Fourier (lp.single 2 (n, i) (1 : ℂ))) =ᵐ[μ] fun k =>
          toLp 2 fun j => if j = i then Complex.exp (-(↑(k * n * (2 * a)) * Complex.I)) else 0) ∧
      ∃ M : Momentum →L[ℂ] Momentum,
        (∀ y, ⇑(M y) =ᵐ[μ] fun k => toLp 2 (blochMatrix a ε₀ t₁ t₂ k *ᵥ ofLp (y k))) ∧
        ∀ ψ, Fourier (hamiltonian ε₀ t₁ t₂ ψ) = M (Fourier ψ)

end Domains.Physics.QuantumMechanics.SSHChain
