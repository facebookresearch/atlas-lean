/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Physlib.QuantumMechanics.Hydrogen.Rydberg
public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint

/-! # Quadratic Stark shift and static electric dipole polarizability

A static uniform electric field `𝓔` along the `z`-axis perturbs an atom by `e 𝓔 z`. For a
non-degenerate ground state of a parity-invariant Hamiltonian the first-order shift vanishes,
and the second-order Rayleigh–Schrödinger shift is `-α₀ 𝓔² / 2` with a nonnegative static
polarizability `α₀`. For the `1s` state of hydrogen, `α_H = (9/2) (4π ε₀) a₀³`.

The second-order shift is written in operator form: the sum over excited states, the continuum
included, of `|⟨k|V|0⟩|² / (E₀ - E_k)` is `-⟨V ψ₀, χ⟩`, where `χ`, orthogonal to `ψ₀`, solves
`(H₀ - E₀) χ = V ψ₀ - ⟨ψ₀, V ψ₀⟩ ψ₀`.

## References

* L. D. Landau and E. M. Lifshitz, *Quantum Mechanics: Non-relativistic Theory*, 2nd ed.,
  Pergamon, 1965, §§38, 76 and 77,
  https://archive.org/details/ost-physics-landaulifshitz-quantummechanics.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace WantedExt.Physics

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- For a partial linear operator `H₀`, a real number `E₀` and vectors `ψ₀`, `v`, the vector
`χ` of the domain of `H₀` is orthogonal to `ψ₀` and solves
`(H₀ - E₀) χ = v - ⟨ψ₀, v⟩ ψ₀`. For a unit vector `ψ₀` the right side is the component of `v`
orthogonal to `ψ₀`, so `χ` is the reduced resolvent of `H₀` at `E₀` applied to `v`.

Source: L. D. Landau and E. M. Lifshitz, *Quantum Mechanics: Non-relativistic Theory*, 2nd ed.,
Pergamon, 1965 (§38, (38.7), pp. 130–131),
https://archive.org/details/ost-physics-landaulifshitz-quantummechanics, where the
first-order coefficients `V_kn / (E_n - E_k)` of the excited states are those of `-χ` for
`v = V ψ_n`; the operator form is not written there. -/
public def IsReducedResolventSolution (H₀ : 𝓗 →ₗ.[ℂ] 𝓗) (E₀ : ℝ) (ψ₀ v : 𝓗)
    (χ : H₀.domain) : Prop :=
  ⟪ψ₀, (χ : 𝓗)⟫_ℂ = 0 ∧ H₀ χ - (E₀ : ℂ) • (χ : 𝓗) = v - ⟪ψ₀, v⟫_ℂ • ψ₀

/-- The second-order Rayleigh–Schrödinger energy shift of the level `E₀` with state `ψ₀`, for
the perturbation whose action on `ψ₀` is `v = V ψ₀`: the real part of `-⟨v, χ⟩`, for a vector
`χ` with `IsReducedResolventSolution H₀ E₀ ψ₀ v χ`, chosen when one exists, and `0` when none
exists. For a self-adjoint `H₀` with a unit eigenvector `ψ₀`, it is the sum over the other
states, the continuous spectrum included, of `|⟨k|V|0⟩|² / (E₀ - E_k)`.

Source: L. D. Landau and E. M. Lifshitz, *Quantum Mechanics: Non-relativistic Theory*, 2nd ed.,
Pergamon, 1965 (§38, (38.9) and the paragraph on the continuous spectrum, p. 131),
https://archive.org/details/ost-physics-landaulifshitz-quantummechanics, which gives the sum;
the operator form is not written there. -/
public noncomputable def secondOrderShift (H₀ : 𝓗 →ₗ.[ℂ] 𝓗) (E₀ : ℝ) (ψ₀ v : 𝓗) : ℝ := by
  classical
  exact if h : ∃ χ, IsReducedResolventSolution H₀ E₀ ψ₀ v χ then
    -(⟪v, (h.choose : 𝓗)⟫_ℂ).re
  else 0

/-- The static electric dipole polarizability `α₀ = 2 e² Σ_{k ≠ 0} |⟨k|z|0⟩|² / (E_k - E₀)` of
the level `E₀` with state `ψ₀`, for a charge `e` and the vector `zψ₀ = z ψ₀`, written as
`-2` times `secondOrderShift H₀ E₀ ψ₀ (e • zψ₀)`.

Source: L. D. Landau and E. M. Lifshitz, *Quantum Mechanics: Non-relativistic Theory*, 2nd ed.,
Pergamon, 1965 (§76, (76.1)–(76.3), pp. 265–266, with §38, (38.9), p. 131),
https://archive.org/details/ost-physics-landaulifshitz-quantummechanics, where `α` is the
coefficient in `ΔE = -α 𝓔² / 2` of the second-order shift. -/
public noncomputable def staticPolarizability (H₀ : 𝓗 →ₗ.[ℂ] 𝓗) (E₀ : ℝ) (ψ₀ : 𝓗) (e : ℝ)
    (zψ₀ : 𝓗) : ℝ :=
  -2 * secondOrderShift H₀ E₀ ψ₀ ((e : ℂ) • zψ₀)

/-- Vanishing linear and negative quadratic Stark shift. Let `H₀` be a self-adjoint operator on
a complex Hilbert space with a unit eigenvector `ψ₀` of eigenvalue `E₀` whose eigenspace is the
line through `ψ₀`, and suppose the spectrum of `H₀` lies in `{E₀} ∪ [E₀ + Δ, ∞)` for some
`Δ > 0`: the ground state is non-degenerate and separated by a gap from all other discrete and
continuum states. Let the parity `P` be a unitary involution commuting with `H₀`
(`P` maps the domain of `H₀` into itself and `H₀ (P x) = P (H₀ x)`), and let `z` be an operator
with `P z P = -z` (`P` maps the domain of `z` into itself and `z (P x) = -P (z x)`) whose domain
contains `ψ₀`. For the perturbation `H_S = e 𝓔 z` with `e > 0` and real `𝓔`:

1. the first-order shift `e 𝓔 ⟨ψ₀, z ψ₀⟩` vanishes;
2. the reduced-resolvent equation for `v = e 𝓔 z ψ₀` has exactly one solution, so the
   second-order shift `ΔE₂ = secondOrderShift H₀ E₀ ψ₀ (e 𝓔 z ψ₀)` is the sum over all excited
   states, the continuum included;
3. `ΔE₂ = -α₀ 𝓔² / 2`, where `α₀ = staticPolarizability H₀ E₀ ψ₀ e (z ψ₀) ≥ 0`, so
   `ΔE₂ ≤ 0`.

The statement keeps the source's hypotheses `‖ψ₀‖ = 1`, `e > 0` and `P² = 1`; the
conclusions do not depend on them.

Source: L. D. Landau and E. M. Lifshitz, *Quantum Mechanics: Non-relativistic Theory*, 2nd ed.,
Pergamon, 1965 (§76, (76.1)–(76.3), pp. 265–266; §38, (38.9) and the paragraph after it,
p. 131), https://archive.org/details/ost-physics-landaulifshitz-quantummechanics.
The source does not prove item 2 in this form; it extends the sum to the continuous spectrum
without a convergence statement.

Source: J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed., Cambridge
University Press, 2020 (§5.1, pp. 296–300), https://doi.org/10.1017/9781108587280
(not consulted). -/
public theorem_wanted quadratic_stark_shift [CompleteSpace 𝓗] (H₀ : 𝓗 →ₗ.[ℂ] 𝓗)
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (ψ₀ : H₀.domain) (_hψ₀ : ‖(ψ₀ : 𝓗)‖ = 1)
    (hE₀ : H₀ ψ₀ = (E₀ : ℂ) • (ψ₀ : 𝓗))
    (hsimple : ∀ φ : H₀.domain, H₀ φ = (E₀ : ℂ) • (φ : 𝓗) → ∃ c : ℂ, (φ : 𝓗) = c • (ψ₀ : 𝓗))
    (Δ : ℝ) (hΔ : 0 < Δ) (hgap : H₀.spectrum ⊆ {(E₀ : ℂ)} ∪ {w : ℂ | E₀ + Δ ≤ w.re})
    (P : 𝓗 →L[ℂ] 𝓗) (hP : ∀ x y : 𝓗, ⟪P x, P y⟫_ℂ = ⟪x, y⟫_ℂ) (_hPP : ∀ x : 𝓗, P (P x) = x)
    (hPH₀ : ∀ x : H₀.domain, ∃ hx : P x ∈ H₀.domain, H₀ ⟨P x, hx⟩ = P (H₀ x))
    (z : 𝓗 →ₗ.[ℂ] 𝓗) (hPz : ∀ x : z.domain, ∃ hx : P x ∈ z.domain, z ⟨P x, hx⟩ = -P (z x))
    (hψ₀z : (ψ₀ : 𝓗) ∈ z.domain) (e 𝓔 : ℝ) (_he : 0 < e) :
    let zψ₀ := z ⟨ψ₀, hψ₀z⟩
    let α₀ := staticPolarizability H₀ E₀ ψ₀ e zψ₀
    let ΔE₂ := secondOrderShift H₀ E₀ ψ₀ (((e * 𝓔 : ℝ) : ℂ) • zψ₀)
    ((e * 𝓔 : ℝ) : ℂ) * ⟪(ψ₀ : 𝓗), zψ₀⟫_ℂ = 0 ∧
    (∃! χ : H₀.domain, IsReducedResolventSolution H₀ E₀ ψ₀ (((e * 𝓔 : ℝ) : ℂ) • zψ₀) χ) ∧
    ΔE₂ = -(1 / 2) * α₀ * 𝓔 ^ 2 ∧ 0 ≤ α₀ ∧ ΔE₂ ≤ 0

open Constants QuantumMechanics SpaceDHilbertSpace in
/-- Exact ground-state polarizability of hydrogen (Dalgarno–Lewis). Take the three-dimensional
hydrogen atom of mass `m` with potential `-k / r`, where `k = e² / (4π ε₀)` for a charge
`e > 0` and `ε₀ > 0`, let `H₀` be the closure of its Hamiltonian `-ℏ² Δ / (2m) - k / r`, put
`a₀ = ℏ² / (m k) = 4π ε₀ ℏ² / (m e²)`, and let `E_{1s} = -m k² / (2 ℏ²)` be its lowest Bohr level
`H.energyLevel 0`. Let `ψ_{1s}(r) = e^{-r/a₀} / √(π a₀³)` and, for a real field `𝓔`,
`ψ⁽¹⁾ = -(m e 𝓔 a₀ / ℏ²) (r² / 2 + a₀ r) cos θ ψ_{1s}`, written with `r cos θ = x₃`. Then
there are vectors of the domain of `H₀`, almost everywhere equal to `ψ_{1s}` and `ψ⁽¹⁾`, such
that `ψ_{1s}` lies in the domain of the position operator `z`, `H₀ ψ_{1s} = E_{1s} ψ_{1s}`,
`ψ⁽¹⁾` is orthogonal to `ψ_{1s}` and solves the first-order inhomogeneous (Sternheimer)
equation `(H₀ - E_{1s}) ψ⁽¹⁾ = -e 𝓔 z ψ_{1s}`, the second-order shift for the perturbation
`e 𝓔 z` is `ΔE_{1s}⁽²⁾ = -(9/4) (4π ε₀) a₀³ 𝓔²`, and the static polarizability is
`α_H = (9/2) (4π ε₀) a₀³`.

The statement keeps the source's hypothesis `e > 0`.

Source: L. D. Landau and E. M. Lifshitz, *Quantum Mechanics: Non-relativistic Theory*, 2nd ed.,
Pergamon, 1965 (§77, (77.9) and the sentence after it, p. 272),
https://archive.org/details/ost-physics-landaulifshitz-quantummechanics, which gives the
polarizability `9/2` in atomic units, `9 a₀³ / 2` in Gaussian units, from parabolic
coordinates. The source does not prove the closed form of `ψ⁽¹⁾`.

Source: A. Dalgarno and J. T. Lewis, "The exact calculation of long-range forces between atoms
by perturbation theory", Proceedings of the Royal Society of London A 233 (1955), 70–74,
https://doi.org/10.1098/rspa.1955.0246 (not consulted), for the closed form of `ψ⁽¹⁾`. -/
public theorem_wanted hydrogen_ground_state_polarizability (H : HydrogenAtom 3)
    (e ε₀ 𝓔 : ℝ) (_he : 0 < e) (hε₀ : 0 < ε₀) (hk : H.k = e ^ 2 / (4 * Real.pi * ε₀)) :
    let a₀ : ℝ := (ℏ : ℝ) ^ 2 / (H.m * H.k)
    let H₀ := H.hamiltonianOperator.closure
    let E₁ : ℝ := H.energyLevel 0
    let ψ1s : Space 3 → ℂ := fun x =>
      ((Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * Real.exp (-‖x‖ / a₀) : ℝ)
    let ψ1 : Space 3 → ℂ := fun x =>
      ((-(H.m * e * 𝓔 * a₀ / (ℏ : ℝ) ^ 2) * (‖x‖ / 2 + a₀) * x 2 : ℝ) : ℂ) * ψ1s x
    ∃ (φ₀ φ₁ : H₀.domain) (hz : (φ₀ : H.HS) ∈ (𝓧 volume (2 : Fin 3)).domain),
      ⇑(φ₀ : H.HS) =ᵐ[volume] ψ1s ∧ ⇑(φ₁ : H.HS) =ᵐ[volume] ψ1 ∧
      H₀ φ₀ = (E₁ : ℂ) • (φ₀ : H.HS) ∧
      ⟪(φ₀ : H.HS), (φ₁ : H.HS)⟫_ℂ = 0 ∧
      H₀ φ₁ - (E₁ : ℂ) • (φ₁ : H.HS) =
        -(((e * 𝓔 : ℝ) : ℂ) • 𝓧 volume (2 : Fin 3) ⟨φ₀, hz⟩) ∧
      secondOrderShift H₀ E₁ φ₀ (((e * 𝓔 : ℝ) : ℂ) • 𝓧 volume (2 : Fin 3) ⟨φ₀, hz⟩) =
        -(9 / 4) * (4 * Real.pi * ε₀) * a₀ ^ 3 * 𝓔 ^ 2 ∧
      staticPolarizability H₀ E₁ φ₀ e (𝓧 volume (2 : Fin 3) ⟨φ₀, hz⟩) =
        9 / 2 * (4 * Real.pi * ε₀) * a₀ ^ 3

end WantedExt.Physics
