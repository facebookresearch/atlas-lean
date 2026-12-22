/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # The Goldberg–Sachs theorem -/

open Set Matrix
open scoped ContDiff

namespace WantedExt.Physics.AsymptoticStructure

@[expose] public section

/-- The covariant derivative of the one-form `k_a = g_{ac} k^c` of a vector field `k` in
coordinates: `∇_b k_a = ∂_b k_a - Γ^c_{ba} k_c`, returned as `asCovDerivLower g k x b a`. -/
noncomputable def asCovDerivLower (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (k : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (b a : Fin 4) : ℝ :=
  fderiv ℝ (fun y => asLower (g y) (k y) a) x (Pi.single b 1) -
    ∑ c, coordChristoffel g x c b a * asLower (g x) (k x) c

/-- The spin coefficients `κ = m^a k^b ∇_b k_a` (geodesy) and `σ = m^a m^b ∇_b k_a` (shear) of a
null vector field `k` with complex null vector `m = (e₂ + i e₃)/√2`, as the pair `(κ, σ)`. -/
noncomputable def asKappaSigma (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (k : (Fin 4 → ℝ) → Fin 4 → ℝ) (e₂ e₃ : Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℂ × ℂ :=
  let m : Fin 4 → ℂ := fun a => ((e₂ a : ℂ) + Complex.I * (e₃ a : ℂ)) / (Real.sqrt 2 : ℂ)
  (∑ a, ∑ b, m a * (k x b : ℂ) * (asCovDerivLower g k x b a : ℂ),
    ∑ a, ∑ b, m a * m b * (asCovDerivLower g k x b a : ℂ))

/-- Bel's criterion for a repeated principal null direction: `C_{abc[d} k_{e]} k^b k^c = 0`,
that is `∑_{b,c} (C_{abcd} k_e - C_{abce} k_d) k^b k^c = 0` for all `a, d, e`, with
`k_e = g_{ef} k^f`. -/
def asIsRepeatedPND (G : Matrix (Fin 4) (Fin 4) ℝ) (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (k : Fin 4 → ℝ) : Prop :=
  ∀ a d e : Fin 4, ∑ b, ∑ c,
    (W a b c d * asLower G k e - W a b c e * asLower G k d) * k b * k c = 0

end

/-- **Goldberg–Sachs theorem.** Let `g` be a smooth Lorentzian metric (signature `(-,+,+,+)`) in
coordinates on an open set `U ⊆ ℝ⁴`, with `R_ab = 0` on `U` (`asCoordRicci`) and Weyl tensor
`C_abcd` (`asCoordWeyl`) vanishing nowhere on `U`. Let `k` be a smooth nowhere-vanishing null
vector field on `U`, completed by smooth fields `n`, `e₂`, `e₃` to a null tetrad with
`k·n = -1` and `m·m̄ = 1` for `m = (e₂ + i e₃)/√2` (`asNullTetradGram`). Write
`κ = m^a k^b ∇_b k_a` and `σ = m^a m^b ∇_b k_a` (`asKappaSigma`). Then:

* pointwise, `k` is a repeated principal null direction, `C_{abc[d} k_{e]} k^b k^c = 0`
  (`asIsRepeatedPND`), if and only if `Ψ₀ = C(k,m,k,m) = 0` and `Ψ₁ = C(k,n,k,m) = 0`;
* the integral curves of `k` form a geodesic shear-free null congruence on `U` (`κ = σ = 0` on
  `U`) if and only if `k` is a repeated principal null direction at every point of `U`.

Sources: J. N. Goldberg, R. K. Sachs, "A theorem on Petrov types", Acta Phys. Polon. 22 (Suppl.)
(1962), 13–23, republished in Gen. Relativ. Gravit. 41 (2009), 433–444,
doi:10.1007/s10714-008-0722-5; E. T. Newman, R. Penrose, J. Math. Phys. 3 (1962), 566–578,
doi:10.1063/1.1724257; R. Penrose, W. Rindler, *Spinors and Space-Time*, Vol. 1 (1984). -/
public theorem_wanted goldberg_sachs (U : Set (Fin 4 → ℝ)) (hU : IsOpen U)
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U)
    (hsymm : ∀ x ∈ U, (g x)ᵀ = g x) (hlor : ∀ x ∈ U, asIsLorentzianMatrix (g x))
    (hvac : ∀ x ∈ U, ∀ j l, asCoordRicci g x j l = 0)
    (hweyl : ∀ x ∈ U, ∃ a b c d, asCoordWeyl g x a b c d ≠ 0)
    (k n e₂ e₃ : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hsmooth : ∀ a, ContDiffOn ℝ ∞ (fun x => k x a) U ∧ ContDiffOn ℝ ∞ (fun x => n x a) U ∧
      ContDiffOn ℝ ∞ (fun x => e₂ x a) U ∧ ContDiffOn ℝ ∞ (fun x => e₃ x a) U)
    (hk : ∀ x ∈ U, k x ≠ 0)
    (htetrad : ∀ x ∈ U, ∀ i j : Fin 4,
      ![k x, n x, e₂ x, e₃ x] i ⬝ᵥ (g x *ᵥ ![k x, n x, e₂ x, e₃ x] j) = asNullTetradGram i j) :
    (∀ x ∈ U, asIsRepeatedPND (g x) (asCoordWeyl g x) (k x) ↔
      asWeylScalars (asCoordWeyl g x) ![k x, n x, e₂ x, e₃ x] 0 = 0 ∧
        asWeylScalars (asCoordWeyl g x) ![k x, n x, e₂ x, e₃ x] 1 = 0) ∧
    ((∀ x ∈ U, asKappaSigma g k (e₂ x) (e₃ x) x = (0, 0)) ↔
      ∀ x ∈ U, asIsRepeatedPND (g x) (asCoordWeyl g x) (k x))

end WantedExt.Physics.AsymptoticStructure
