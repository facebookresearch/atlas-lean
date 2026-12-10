/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Hyperbolic.Lorentzian

/-! # Negative Killing energy where the Killing field is spacelike -/

namespace WantedExt.Physics

open MathlibExt.Hyperbolic

/-- Killing energy in a time-oriented Lorentzian vector space of signature `(-,+,…,+)`.
We use a time-oriented orthonormal frame: `Minkowski n` has dimension `n + 1`, so `1 ≤ n`
expresses dimension at least two. The positive first coordinate chooses the future orientation.
The closed future causal cone includes zero, and `E p = -lorentzForm p ξ`.

1. A spacelike `ξ` admits a future timelike `p` with `E p < 0`.
2. A future timelike `ξ` gives `E p > 0` for every nonzero future causal `p`.
3. A nonzero future null `ξ` gives `E p ≥ 0` for every future causal `p`; for nonzero `p`,
   equality holds exactly when `p` is a positive multiple of `ξ`.

This pointwise result is the kinematic core of the Penrose process.

Sources: G. J. Galloway, *Notes on Lorentzian causality*, §1.1, Definition 1.1 and
Proposition 1.1, Eq. (1.5), https://www.math.miami.edu/~galloway/vienna-course-notes.pdf.
The null equality case follows from equality in the spatial Cauchy–Schwarz inequality.
R. Penrose and R. M. Floyd, *Extraction of rotational energy from a black hole*,
Nature Physical Science 229 (1971), 177–179, https://doi.org/10.1038/physci229177a0.
R. M. Wald, *General Relativity* (1984), Chapter 12,
https://doi.org/10.7208/chicago/9780226870373.001.0001. -/
public theorem_wanted negativeKillingEnergy (n : ℕ) (hdim : 1 ≤ n) (ξ : Minkowski n) :
    let E : Minkowski n → ℝ := fun p => -lorentzForm p ξ
    let futureCausal : Minkowski n → Prop := fun p => lorentzForm p p ≤ 0 ∧ 0 ≤ p.1
    (IsSpacelike ξ → ∃ p : Minkowski n, IsFutureTimelike p ∧ E p < 0) ∧
    (IsFutureTimelike ξ → ∀ p : Minkowski n, p ≠ 0 → futureCausal p → 0 < E p) ∧
    (ξ ≠ 0 → IsLightlike ξ → 0 < ξ.1 → ∀ p : Minkowski n, futureCausal p →
      0 ≤ E p ∧ (p ≠ 0 → (E p = 0 ↔ ∃ a : ℝ, 0 < a ∧ p = a • ξ)))

end WantedExt.Physics
