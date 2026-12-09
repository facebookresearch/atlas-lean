/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import PhyslibExt.ContinuumMechanics.ControlVolumes

/-! # Conserved combinations in multispecies transport on a box -/

namespace WantedExt.EarthScience

open MeasureTheory

/-- Conserved combinations in multispecies transport on a nondegenerate closed box
`Ω = Set.Icc a b = ∏ i, [a i, b i]` in `Fin 3 → ℝ` with `a i < b i`, over an open time
interval `I`: if the species concentrations `c` and fluxes `J` are continuously
differentiable on a neighbourhood of `I × Ω` and satisfy `c_t + ∇·J = S r(c)` with
stoichiometric matrix `S` and continuous rates `r`, then for every real left-null vector
`ℓ` of `S`, the rate of the `ℓ`-weighted total is minus the `ℓ`-weighted outward boundary
flux, and the total is constant on `I` when that flux vanishes at all times in `I`. The
boundary term is the face-by-face outward flux `ControlVolumes.boxOutwardFlux`, with outward
normals; per-species no-flux implies the vanishing weighted-flux hypothesis by linearity.
With molar concentrations, element-count rows of a balanced stoichiometric matrix give the
interpretation as conserved element amounts; an arbitrary left-null row need not be an
element-count row. Other domains are not covered.

Sources: OpenStax, _Calculus Volume 3_, Section 6.8, the divergence theorem (Theorem 6.20),
`https://openstax.org/books/calculus-volume-3/pages/6-8-the-divergence-theorem`; J. B. Rawlings
and J. G. Ekerdt, _Chemical Reactor Analysis and Design Fundamentals_, 2nd edition, Nob Hill
Publishing, freely distributed by the authors at
`https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/`, Exercise 2.8, Equation 2.67, the
element balance of a balanced stoichiometric matrix (pp. 58–59). -/
public theorem_wanted multispecies_transport_conserved_combinations
    (n m : ℕ) (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i)
    (I : Set ℝ) (hI : IsOpen I) (hIconv : Convex ℝ I)
    (c : ℝ → (Fin 3 → ℝ) → Fin n → ℝ)
    (J : ℝ → (Fin 3 → ℝ) → Fin n → Fin 3 → ℝ)
    (S : Fin n → Fin m → ℝ) (r : (Fin n → ℝ) → Fin m → ℝ)
    (l : Fin n → ℝ)
    (U : Set (ℝ × (Fin 3 → ℝ))) (hU : IsOpen U)
    (hsub : Set.prod I (Set.Icc a b) ⊆ U)
    (hc : ContDiffOn ℝ 1 (Function.uncurry c) U)
    (hJ : ContDiffOn ℝ 1 (Function.uncurry J) U)
    (hr : Continuous r)
    (hpde : ∀ t ∈ I, ∀ x ∈ Set.Icc a b, ∀ i,
      deriv (fun τ => c τ x i) t
        + MathlibExt.Probability.FokkerPlanck.divergence (fun y k => J t y i k) x
        = ∑ j, S i j * r (c t x) j)
    (hcons : ∀ j, ∑ i, l i * S i j = 0) :
    (∀ t ∈ I, HasDerivAt (fun τ => ∫ x in Set.Icc a b, ∑ i, l i * c τ x i)
      (-ControlVolumes.boxOutwardFlux (n := 2) a b
        (fun x k => ∑ i, l i * J t x i k)) t)
    ∧ ((∀ t ∈ I, ControlVolumes.boxOutwardFlux (n := 2) a b
          (fun x k => ∑ i, l i * J t x i k) = 0)
        → ∀ t₁ ∈ I, ∀ t₂ ∈ I,
          (∫ x in Set.Icc a b, ∑ i, l i * c t₁ x i)
            = ∫ x in Set.Icc a b, ∑ i, l i * c t₂ x i)

end WantedExt.EarthScience
