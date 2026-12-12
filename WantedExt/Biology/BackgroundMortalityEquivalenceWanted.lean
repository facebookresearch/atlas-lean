/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Domains.Biology.Ecology.InteractionRatesReplicator

@[expose] public section

namespace WantedExt.Biology.BackgroundMortalityEquivalenceWanted

open WantedExt.Biology.InteractionRatesReplicatorWanted (focalFertility)
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex replicatorField)

/-- **Equivalence of background mortality and post-reproductive survival.**
For a finite nonempty strategy set, focal survival probabilities `s`, nonnegative offspring
matrix `W`, and no background fertility, compare continuous background mortality `Ψ` with
post-reproductive survival `s_b = 1 / (1 + Ψ)`. Focal fertility `V` already includes survival.
Assume nonnegative background mortality, positive carrying capacity, and positive mean focal
fertility at the frequency vector `q` in the simplex; boundary frequency vectors are allowed.

Evaluate each frequency field at its own displayed density nullcline, `n_dyn` or `n_pf`.
Both densities annul their respective density equations. The stationary frequency points
coincide, and the payoff-based frequency field is `s_b` times the dynamics-based field.
The nullcline juvenile survival factors satisfy `J_dyn = J_pf / s_b`, where `J = 1 - n / K`,
and the dynamics-based nullcline has the stated expression in terms of `s_b`.

Source: K. Argasinski and M. Broom, "Interaction rates, vital rates, background fitness and
replicator dynamics: how to embed evolutionary game structure into realistic population
dynamics", Theory in Biosciences 137 (2018), 33–50, "Two distinct approaches to background
fitness", Eqs. (9)–(11), and Appendix 2, Theorem 1, Eq. (31),
https://doi.org/10.1007/s12064-017-0257-y. -/
public theorem_wanted background_mortality_post_reproductive_survival_equivalence
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (s : (ι → ℝ) → ι → ℝ) (W : Matrix ι ι ℝ)
    (hs : ∀ q ∈ simplex ι, ∀ i, 0 ≤ s q i ∧ s q i ≤ 1)
    (hW : ∀ i j, 0 ≤ W i j)
    (K Ψ s_b : ℝ) (hK : 0 < K) (hΨ : 0 ≤ Ψ) (hs_b : s_b = 1 / (1 + Ψ))
    (q : ι → ℝ) (hq : q ∈ simplex ι)
    (hV : 0 < ∑ i, q i * focalFertility s W q i) :
    let V := focalFertility s W q
    let Vbar := ∑ i, q i * V i
    let sbar := ∑ i, q i * s q i
    let A_dyn := fun (n : ℝ) =>
      Matrix.replicateCol ι (fun i => V i * (1 - n / K) + s q i)
    let A_pf := fun (n : ℝ) =>
      Matrix.replicateCol ι (fun i => V i * (1 - n / K) + s_b * s q i)
    let G_dyn := fun (n : ℝ) => n * (Vbar * (1 - n / K) + sbar - 1 - Ψ)
    let G_pf := fun (n : ℝ) => n * (Vbar * (1 - n / K) + s_b * sbar - 1)
    let n_dyn := (1 - (Ψ + 1 - sbar) / Vbar) * K
    let n_pf := (1 - (1 - s_b * sbar) / Vbar) * K
    (G_dyn n_dyn = 0 ∧ G_pf n_pf = 0) ∧
    ((∀ i, replicatorField (A_dyn n_dyn) q i = 0) ↔
      (∀ i, replicatorField (A_pf n_pf) q i = 0)) ∧
    (∀ i, replicatorField (A_pf n_pf) q i =
      s_b * replicatorField (A_dyn n_dyn) q i) ∧
    (1 - n_dyn / K = (1 - n_pf / K) / s_b) ∧
    n_dyn = (1 - (1 - s_b * sbar) / (s_b * Vbar)) * K

end WantedExt.Biology.BackgroundMortalityEquivalenceWanted
