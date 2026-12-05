/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
import Domains.Biology.Ecology.BoundaryESSStability

/-!
# Strict Nash equilibria are asymptotically stable

For a finite symmetric game with payoff matrix `A`, a strict Nash equilibrium `p` is
asymptotically stable for the replicator equation `ẋ_i = x_i ((A x)_i - x · A x)` on the simplex
`Δ`: it is Lyapunov stable on `Δ`, and every solution that starts in `Δ` close enough to `p`
converges to `p`. This is part (b) of the folk theorem of evolutionary game theory as Hofbauer
and Sigmund state it. A strict Nash equilibrium is an evolutionarily stable state, since the
second condition of an ESS then holds vacuously, so the theorem follows from the asymptotic
stability of every ESS,
`Domains.Biology.Ecology.BoundaryESSStability.isAsymptoticallyStable_of_isESS`.

## Main results

* `WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted.IsStrictNash.asymptoticallyStable`:
  for every payoff matrix, a strict Nash equilibrium is Lyapunov stable on `Δ` and attracts every
  solution that starts in `Δ` close enough to it.

## References

* Josef Hofbauer and Karl Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.)
  40 (2003), no. 4, 479–519: §2.1, eq. (2), p. 481 (strict Nash equilibria of a symmetric game);
  §2.2, p. 482 (stable, attracting and asymptotically stable rest points); §2.3, p. 482 (the folk
  theorem, part (b)); §2.6, p. 486 (after Theorem 7: an ESS is an asymptotically stable rest
  point).
-/

namespace WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

open Matrix Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted

variable {ι : Type*} [Fintype ι]

@[expose] public section

/-- `p` is a **strict Nash equilibrium** of `A`: `p ∈ Δ` and `q · A p < p · A p` for every
`q ∈ Δ` with `q ≠ p`. -/
def IsStrictNash (A : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  p ∈ simplex ι ∧ ∀ q ∈ simplex ι, q ≠ p → q ⬝ᵥ A *ᵥ p < p ⬝ᵥ A *ᵥ p

end

-- A strict Nash equilibrium is an evolutionarily stable state: the second condition of an ESS
-- holds vacuously.
public theorem IsStrictNash.isESS {A : Matrix ι ι ℝ} {p : ι → ℝ} (h : IsStrictNash A p) :
    IsESS A p :=
  ⟨h.1, fun q hq hne => Or.inl (h.2 q hq hne)⟩

/-- **Folk theorem (b)** (Hofbauer and Sigmund 2003, §2.3). For every payoff matrix `A` and every
strict Nash equilibrium `p` of `A`, `p` is Lyapunov stable on `Δ`, and there is `δ > 0` such that
every solution of the replicator equation starting in `Δ` within `δ` of `p` converges to `p`.

A strict Nash equilibrium is an ESS, since the second condition of an ESS then holds vacuously,
so this follows from the asymptotic stability of every ESS,
`Domains.Biology.Ecology.BoundaryESSStability.isAsymptoticallyStable_of_isESS`.

Source: J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.)
40 (2003) 479–519, §2.3, p. 482, part (b) of the folk theorem. -/
public theorem IsStrictNash.asymptoticallyStable {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (h : IsStrictNash A p) :
    IsLyapunovStable A p ∧ ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsReplicatorSolution A x →
      x 0 ∈ simplex ι → ‖x 0 - p‖ < δ → Tendsto x atTop (𝓝 p) := by
  obtain ⟨hp, -, hstable, hattract⟩ :=
    Domains.Biology.Ecology.BoundaryESSStability.isAsymptoticallyStable_of_isESS h.isESS
  exact ⟨⟨hp, hstable⟩, hattract⟩

end WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted
