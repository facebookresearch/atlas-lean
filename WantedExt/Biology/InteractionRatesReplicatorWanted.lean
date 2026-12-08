/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Replicator dynamics with density-dependent recruitment

Interaction-rate rescaling, frequency and size equations, and fixed-frequency density attraction.
-/

@[expose] public section

namespace WantedExt.Biology.InteractionRatesReplicatorWanted

open Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex replicatorField)

/-- Expected focal-game offspring, weighted by survival against each pure opponent.
Here `W i j` denotes `W_i(e_j)` and `Pi.single j 1` is the pure strategy `e_j`. -/
def focalFertility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : (ι → ℝ) → ι → ℝ) (W : Matrix ι ι ℝ) (q : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, q j * s (Pi.single j 1) i * W i j

/-- **Replicator dynamics from interaction rates with density-dependent recruitment.**
For a finite nonempty strategy set, independent Poisson events with rate `τ`, expected
newborn production `W`, and death probability `d` contribute per-capita rates `τ * W`
and `τ * d` to the deterministic mean-field count equation. The hypothesis `hcounts`
is that equation for a focal game and an aggregated background class with rate `τB`,
mean fertility `WB`, and mean death probability `dB`. Focal offspring `V` already
include participant survival; all newborns have recruitment factor `1 - n / K`, with carrying
capacity `K > 0`.

Time is rescaled from the original count trajectory `N` by evaluating it at `t / τF`, where the
focal rate is `τF > 0`.
With `θ = τB / τF`, `Φ = θ * WB`, and `Ψ = θ * dB`, wherever total size is nonzero,
frequencies lie in the simplex and satisfy the displayed frequency equation through
the existing `replicatorField`; total size satisfies the density equation `G`.
The matrix `A q n` repeats the effective focal fitness in every column, allowing
frequency-dependent survival without an additional linearity assumption.

For each fixed frequency vector with positive total fertility, the density nullcline
is a zero of `G`, and `G` is logistic. Every global forward scalar solution with
positive initial size converges to the nullcline if it is positive, and to zero if it
is nonpositive, including the zero case. This sign refinement is required on the
positive half-line; the source's Figure 6 describes a negative rest size as extinction.

Source: K. Argasinski and M. Broom, "Interaction rates, vital rates, background fitness
and replicator dynamics: how to embed evolutionary game structure into realistic
population dynamics", Theory in Biosciences 137 (2018), 33–50, The general model,
Eqs. (1)–(8), https://doi.org/10.1007/s12064-017-0257-y. -/
public theorem_wanted interaction_rates_replicator_and_density_attraction
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (s : (ι → ℝ) → ι → ℝ) (W : Matrix ι ι ℝ)
    (hs : ∀ q ∈ simplex ι, ∀ i, 0 ≤ s q i ∧ s q i ≤ 1)
    (hW : ∀ i j, 0 ≤ W i j)
    (τF τB WB dB K : ℝ) (hτF : 0 < τF) (hτB : 0 ≤ τB)
    (hWB : 0 ≤ WB) (hdB : 0 ≤ dB ∧ dB ≤ 1) (hK : 0 < K) :
    let θ := τB / τF
    let Φ := θ * WB
    let Ψ := θ * dB
    let V := focalFertility s W
    let A := fun (q : ι → ℝ) (n : ℝ) =>
      Matrix.replicateCol ι (fun i => V q i * (1 - n / K) + s q i)
    let G := fun (q : ι → ℝ) (n : ℝ) =>
      n * ((Φ + ∑ i, q i * V q i) * (1 - n / K) + ∑ i, q i * s q i - 1 - Ψ)
    (∀ (N : ℝ → ι → ℝ),
      let m := fun t => ∑ i, N t i
      let p := fun t i => N t i / m t
      ∀ (hnonneg : ∀ t, 0 ≤ t → ∀ i, 0 ≤ N t i)
        (hcounts : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun u => N u i)
          (N t i * ((τF * V (p t) i + τB * WB) * (1 - m t / K) +
            τF * (s (p t) i - 1) - τB * dB)) t),
      let n := fun t => m (t / τF)
      let q := fun t => p (t / τF)
      ∀ t, 0 ≤ t → n t ≠ 0 →
        q t ∈ simplex ι ∧
        (∀ i, HasDerivAt (fun u => q u i) (replicatorField (A (q t) (n t)) (q t) i) t ∧
          replicatorField (A (q t) (n t)) (q t) i =
            q t i * ((V (q t) i - ∑ j, q t j * V (q t) j) * (1 - n t / K) +
              s (q t) i - ∑ j, q t j * s (q t) j)) ∧
        HasDerivAt n (G (q t) (n t)) t) ∧
    (∀ (q : ι → ℝ) (hq : q ∈ simplex ι)
      (hfertility : 0 < Φ + ∑ i, q i * V q i),
      let ntilde := (1 - (Ψ + 1 - ∑ i, q i * s q i) / (Φ + ∑ i, q i * V q i)) * K
      (G q ntilde = 0 ∧
        ∀ z, G q z = z * (Φ + ∑ i, q i * V q i) * (ntilde - z) / K) ∧
      ∀ (x : ℝ → ℝ) (hx0 : 0 < x 0)
        (hsolution : ∀ t, 0 ≤ t → HasDerivAt x (G q (x t)) t),
        (0 < ntilde → Tendsto x atTop (𝓝 ntilde)) ∧
        (ntilde ≤ 0 → Tendsto x atTop (𝓝 0)))

end WantedExt.Biology.InteractionRatesReplicatorWanted
