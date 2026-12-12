/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.MultitypeFinalSize
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Convergence of the fixed-point iteration for the multitype final-size equation

For a closed epidemic with finitely many susceptible classes `X` and infected classes `Y`, the
final fractions of cases of each infected class solve the fixed-point equation `π = F(π)` of the
multitype final-size map `F` (`Domains.Biology.Epidemiology.MultitypeFinalSize.finalSizeMap`,
equation (14) of Barril, Bliman and Cuadrado). `finalSizeMap_iterate_tendsto` states that the
Jacobian of `F` at the origin is the next-generation matrix `G`, and their Theorem 1 with the
interior of the positive cone in the last clause, as in their Proposition 9: with `R₀ = ρ(G)`,
if `R₀ < 1` every orbit of `F` in the positive cone tends to `0`; if `R₀ > 1` the orbits
starting above `v⁰` tend to a nonzero fixed point, and so do those starting in the interior of
the cone when this is the only nonzero fixed point.

## References

* C. Barril, P.-A. Bliman and S. Cuadrado, "Final size for epidemic models with asymptomatic
  transmission", Bull. Math. Biol. 85 (2023) 52, https://doi.org/10.1007/s11538-023-01159-y,
  Section 2.3 (equations (13)–(14) and Theorem 1) and Appendix A (Propositions 7–9).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MultitypeFinalSizeIterationWanted

open Filter Topology
open Domains.Biology.Epidemiology.MultitypeFinalSize
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- **Multitype final-size equation and convergence of its fixed-point iteration** (Theorem 1 of
Barril, Bliman and Cuadrado, with Proposition 9 for the last clause). Let `X` (susceptible
classes) and `Y` (infected classes) be finite. Let `s₀ j ≥ 0` be the initial fraction of
type-`x_j` susceptibles, with `∑_j s₀ j = 1`; let `R j i ≥ 0` be the expected number of
type-`x_j` susceptibles infected by one type-`y_i` case in a fully susceptible population, with
`R j i = 0` when `s₀ j = 0` (as the source notes, there is then no one to infect); and let
`p j k ≥ 0`, with `∑_k p j k = 1`, be the probability that an infected type-`x_j` susceptible
becomes a type-`y_k` case. Let `F = finalSizeMap s₀ R p`,
`F_k(w) = ∑_j (1 - exp(-∑_i R j i / s₀ j · w_i)) s₀ j p j k`, let `G = nextGenerationMatrix R p`,
`G k i = ∑_j R j i · p j k`, let `R₀ = ρ(G)`, the spectral radius of `G` (`R0 G 1`), and let
`v⁰_i = ∑_j s₀ j · p j i` (`finalSizeBound`). The positive cone is `{w : w_i ≥ 0 for all i}` and
its interior is `{w : w_i > 0 for all i}`. Then:

1. `F` has Fréchet derivative `G` at the origin: its Jacobian there is the next-generation
   matrix.
2. If `R₀ < 1`, then `0` is the only fixed point of `F` in the positive cone, and `F^l(w) → 0` as
   `l → ∞` for every `w` in the positive cone.
3. If `R₀ > 1`, then `F` has a fixed point `v̄ ≠ 0` in the positive cone such that
   `F^l(w) → v̄` for every `w` with `w_i ≥ v⁰_i` for all `i`; and if `v̄` is the only nonzero
   fixed point of `F` in the positive cone, then `F^l(w) → v̄` for every `w` in the interior of
   the positive cone.

The last clause is stated for the interior of the positive cone, as in Proposition 9 of the
source. The normalizations `∑_j s₀ j = 1` and `∑_k p j k = 1` are the source's (initial
susceptible fractions and the rows of `p` each sum to `1`); the conclusion does not need them.
The source derives the equation `π = F(π)` for the final fractions `π_k` of type-`y_k` cases by a
test-individual argument (Section 2.3, equations (11)–(13)); that modelling step is not stated
here.

Source: C. Barril, P.-A. Bliman and S. Cuadrado, "Final size for epidemic models with
asymptomatic transmission", Bull. Math. Biol. 85 (2023) 52, Section 2.3 (equation (14) and
Theorem 1) and Appendix A (equation (A1) and Propositions 7–9). -/
theorem_wanted finalSizeMap_iterate_tendsto {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] {s₀ : X → ℝ} (hs₀ : ∀ j, 0 ≤ s₀ j) (_hs₀sum : ∑ j, s₀ j = 1)
    {R : X → Y → ℝ} (hR : ∀ j i, 0 ≤ R j i) (hRs : ∀ j i, s₀ j = 0 → R j i = 0)
    {p : X → Y → ℝ} (hp : ∀ j k, 0 ≤ p j k) (_hpsum : ∀ j, ∑ k, p j k = 1) :
    HasFDerivAt (finalSizeMap s₀ R p)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (nextGenerationMatrix R p))) 0 ∧
      (R0 (nextGenerationMatrix R p) 1 < 1 →
        (∀ w, 0 ≤ w → finalSizeMap s₀ R p w = w → w = 0) ∧
          ∀ w, 0 ≤ w → Tendsto (fun l => (finalSizeMap s₀ R p)^[l] w) atTop (𝓝 0)) ∧
      (1 < R0 (nextGenerationMatrix R p) 1 →
        ∃ v, 0 ≤ v ∧ v ≠ 0 ∧ finalSizeMap s₀ R p v = v ∧
          (∀ w, finalSizeBound s₀ p ≤ w →
            Tendsto (fun l => (finalSizeMap s₀ R p)^[l] w) atTop (𝓝 v)) ∧
          ((∀ u, 0 ≤ u → u ≠ 0 → finalSizeMap s₀ R p u = u → u = v) →
            ∀ w, (∀ i, 0 < w i) → Tendsto (fun l => (finalSizeMap s₀ R p)^[l] w) atTop (𝓝 v)))

end WantedExt.Biology.Epidemiology.MultitypeFinalSizeIterationWanted
