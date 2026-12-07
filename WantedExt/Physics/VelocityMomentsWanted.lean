/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Velocity moments of plasma species -/

namespace WantedExt.Physics

open MeasureTheory
open scoped BigOperators

/-- At a fixed position and time, each species has positive mass, real charge, and a measurable
nonnegative velocity density on Euclidean three-space. Integrability of the density and its
norm-squared-weighted density gives finite particle flux and centered second moments. Number
density is the zeroth moment, particle flux is the first moment, and species charge and current
densities are charge times these moments. Total sources are sums over a finite indexed family;
a singleton family gives the single-species statement. Coordinates `0, 1, 2` denote `x, y, z`.

Bulk velocity, the full pressure tensor, and scalar pressure are defined only with a proof of
positive number density. The tensor is mass times the centered second moment, and scalar
pressure is one third of its trace, with no isotropy assumption. At zero number density the
distribution vanishes almost everywhere, and particle flux and both species sources vanish.

Source: Richard Fitzpatrick, *Plasma Physics*, "Moments of Distribution Function",
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html, Eqs. (4.4)–(4.8) and
(4.11)–(4.14). The source's bold lowercase pressure tensor is denoted by `P` here. -/
public theorem_wanted velocity_moments {S : Type*} [Fintype S]
    (m q : S → ℝ) (f : S → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hm : ∀ s, 0 < m s) (hf : ∀ s, Measurable (f s))
    (hf_nonneg : ∀ s v, 0 ≤ f s v) (hf_integrable : ∀ s, Integrable (f s) volume)
    (hf_second : ∀ s, Integrable (fun v => ‖v‖ ^ 2 * f s v) volume) :
    let n : S → ℝ := fun s => ∫ v, f s v
    let Γ : S → Fin 3 → ℝ := fun s i => ∫ v, v i * f s v
    let ρ : S → ℝ := fun s => q s * n s
    let J : S → Fin 3 → ℝ := fun s i => q s * Γ s i
    let ρTotal : ℝ := ∑ s, ρ s
    let JTotal : Fin 3 → ℝ := fun i => ∑ s, J s i
    ρTotal = ∑ s, q s * n s ∧
    (∀ i, JTotal i = ∑ s, q s * Γ s i) ∧
    ∀ s,
      0 ≤ n s ∧
      (∀ i, Integrable (fun v => v i * f s v) volume) ∧
      (n s = 0 → f s =ᵐ[volume] 0 ∧ Γ s = 0 ∧ ρ s = 0 ∧ J s = 0) ∧
      ∃ (u : 0 < n s → EuclideanSpace ℝ (Fin 3))
        (P : 0 < n s → Fin 3 → Fin 3 → ℝ) (p : 0 < n s → ℝ),
        (∀ hn i, u hn i = Γ s i / n s) ∧
        (∀ hn i j,
          Integrable (fun v => (v i - u hn i) * (v j - u hn j) * f s v) volume ∧
          P hn i j = m s * ∫ v, (v i - u hn i) * (v j - u hn j) * f s v) ∧
        (∀ hn, p hn = (1 / 3 : ℝ) * ∑ i, P hn i i)

end WantedExt.Physics
