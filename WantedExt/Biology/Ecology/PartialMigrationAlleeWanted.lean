/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.PartialMigrationAllee
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Evolutionary stability of partial migration under a migrant Allee effect

The eco-evolutionary (Darwinian) map of the partial migration model of
`Domains.Biology.Ecology.PartialMigrationAllee` moves the migrant fraction `φ` by Lande's
equation `φ ↦ φ + σ²/(2 R₀) ∂_v R₀`. Under (H1)–(H3) and the existence of carrying capacities
`x̃_N` and `x̂_M > C₀` (`Model.Assumptions`), with `q x̂_M < x̃_N` and `p x̃_N < x̂_M`, that module
proves that `(x*(φ*), φ*)` is an equilibrium of this map for every `σ²`, that `x*(φ*)` is locally
asymptotically stable for the ecological map at `φ*`, and that no fraction other than `φ*` is
evolutionarily stable. Recorded here is the remaining clause of Trivedi, Singh and Mohapatra's
Theorem 3.3, under the same hypotheses together with `f_M` and `f_N` continuously differentiable
on `(0, ∞)` and `f_N'(x̃_N) < 0`: for small `σ² > 0` the equilibrium is locally asymptotically
stable for the eco-evolutionary map.

## References

* Y. Trivedi, R. Singh and A. Mohapatra, *The evolutionary stability of partial migration with Allee
  effects*, Journal of Difference Equations and Applications 30 (2024) 1172–1193,
  doi:10.1080/10236198.2024.2339334; numbering of arXiv:2203.00321v1, the version read (the journal
  version was not consulted): (H1)–(H3), Theorem 3.3, Definition 3.2 and the Appendix.
-/

@[expose] public section

open Set MathlibExt.Dynamics.FixedPointStability Domains.Biology.Ecology.PartialMigrationAllee

namespace WantedExt.Biology.Ecology.PartialMigrationAlleeWanted

/-- **Stability of the eco-evolutionary equilibrium of partial migration for slow evolution**
(Trivedi, Singh and Mohapatra, J. Difference Equ. Appl. 30 (2024), numbering of arXiv:2203.00321v1:
Theorem 3.3). Let the partial migration model `M` satisfy (H1)–(H3) with mode `C₀`, Allee threshold
`A` and carrying capacities `x̃_N` (`KN`) and `x̂_M > C₀` (`KM`), as in `Model.Assumptions`, let
`f_M` and `f_N` be continuously differentiable on `(0, ∞)` with `f_N'(x̃_N) < 0`, and let
`q x̂_M < x̃_N` and `p x̃_N < x̂_M`. Then there is `σ₀ > 0` such that for every `σ²` with
`0 < σ² < σ₀` the equilibrium `(x*(φ*), φ*)` (`Model.essState`, `Model.essFraction`) is locally
asymptotically stable for the eco-evolutionary map `Model.darwinianMap σ²`, relative to the
nonnegative orthant times `[0, 1]`.

Trivedi, Singh and Mohapatra's version: under (H1)–(H3) as they state them (see
`Model.Assumptions`), which include `q s_M < s_N`, `p s_N < s_M`, smooth `f_M` and `f_N` with
`f_N' < 0`, and, for every `φ ∈ (0, 1)`, at most one root of `Q_φ = 1` in `(0, C₀ / d₁(φ))`, and
with `q x̂_M < x̃_N` and `p x̃_N < x̂_M`, the equilibrium is locally asymptotically stable for small
positive `σ²`; its Appendix shows that the dominant eigenvalue of the Jacobian at
`(x*(φ*), φ*)` is real and lies in `(0, 1)`.

Source: Y. Trivedi, R. Singh and A. Mohapatra, J. Difference Equ. Appl. 30 (2024) 1172–1193,
numbering of arXiv:2203.00321v1 (the version read): Theorem 3.3 and the Appendix. -/
public theorem_wanted isLocallyAsymptoticallyStableOn_darwinianMap_essState {M : Model}
    {C₀ A KN KM : ℝ} (h : M.Assumptions C₀ A KN KM) (hq : M.q * KM < KN) (hp : M.p * KN < KM)
    (hfM : ContDiffOn ℝ 1 M.fM (Ioi 0)) (hfN : ContDiffOn ℝ 1 M.fN (Ioi 0))
    (hfN' : deriv M.fN KN < 0) :
    ∃ σ₀ > 0, ∀ σsq, 0 < σsq → σsq < σ₀ →
      IsLocallyAsymptoticallyStableOn (M.darwinianMap σsq) (Ici 0 ×ˢ Icc 0 1)
        (M.essState KM KN, M.essFraction KM KN)

end WantedExt.Biology.Ecology.PartialMigrationAlleeWanted
