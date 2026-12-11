# Equilibria and saddle-node bifurcations of vaccination adaptive dynamics

Let `π : ℝ → ℝ` be
smooth with `IsRiskFunction π p*`: non-increasing on `[0, 1]`, `π 0 = 1`, `π = 0` on `[p*, 1]` and
`p* ≤ 1`. Write `E = payoff r π` and `f = adaptiveField r ε π`, so that
`f(P) = π(P) - r - ε π'(P) (1 - P)` (`adaptiveField_eq`). An equilibrium is a zero of `f` in
`[0, 1]`; it is stable when `f'(P) < 0` and unstable when `f'(P) > 0`. Unless stated otherwise,
`0 < r < 1` and `0 ≤ ε ≤ 1`.

1. `f` has a zero in `(0, p*)`, and every equilibrium lies in `(0, p*)`.
2. Let `π` be convex on `[0, 1]`.
   * There is exactly one equilibrium `P₀`, and `P₀ ∈ (0, p*)`. It is stable: `f > 0` on
     `[0, P₀)`, `f < 0` on `(P₀, 1]` and `f'(P₀) < 0`, and for some `δ, C, α > 0` every solution
     of `Ṗ = f(P)` defined for `t ≥ 0` with `|P(0) - P₀| < δ` satisfies
     `|P(t) - P₀| ≤ C exp(-α t) |P(0) - P₀|`.
   * Against residents playing `P₀`, no strategy pays more: `E(P, ε P + (1 - ε) P₀) ≤ E(P₀, P₀)`
     for every `P ∈ [0, 1]`, strictly for `P ≠ P₀` when `ε > 0`. In the game at the fixed uptake
     `P₀`, for `ε > 0`, `E(P₀, P₀) < E(0, P₀)`.
   * Exactly one `x ∈ [0, 1]` has `π(x) = r`, and `x ≤ P₀`.
   * The equilibrium decreases strictly in `r` and increases strictly in `ε`: for `r₁ < r₂`, the
     equilibria `P₁` at `r₁` and `P₂` at `r₂` satisfy `P₂ < P₁`, and for `ε₁ < ε₂`, the
     equilibria `P₁` at `ε₁` and `P₂` at `ε₂` satisfy `P₁ < P₂`.
   * For each `ε`, exactly one `P₁ ∈ [0, 1]` has `π(P₁) - ε π'(P₁) (1 - P₁) = 1`. It lies in
     `[0, p*)`, it is `0` exactly when `ε = 0`, every equilibrium for every `r` exceeds it, and
     for every `δ > 0` there is `r₁ ∈ (0, 1)` such that the equilibria for `r₁ < r < 1` are below
     `P₁ + δ`.
   * If `π > 0` on `[0, p*)`, and `a ≤ P ≤ b` for every equilibrium `P` for every `r` and `ε`,
     then `a ≤ 0` and `p* ≤ b`.
3. If `f'(P) ≠ 0` at every equilibrium `P`, there are finitely many equilibria, their number is
   odd, and an equilibrium is stable exactly when an even number of equilibria lie below it.
4. For each `ε`, the pairs `(r, P)` with `0 < r < 1` and `P` an equilibrium are the points
   `(g(P), P)` with `P ∈ [0, 1]` and `0 < g(P) < 1`, where `g(P) = π(P) - ε π'(P) (1 - P)`. For
   each `r`, the pairs `(ε, P)` with `0 ≤ ε ≤ 1` and `P` an equilibrium are the points
   `(h(P), P)` with `P ∈ [0, 1]`, `π'(P) (1 - P) ≠ 0` and `0 ≤ h(P) ≤ 1`, where
   `h(P) = (π(P) - r) / (π'(P) (1 - P))`, and the points `(ε, P)` with `0 ≤ ε ≤ 1`,
   `P ∈ [0, p*)`, `π'(P) = 0` and `π(P) = r`.
   * If `f'(P) ≠ 0` at every equilibrium `P` for `rc ∈ (0, 1)` and `εc ∈ [0, 1]`, there is `η > 0`
     such that, for every real `r` with `|r - rc| < η`, the field for `r` and `εc` has a nonzero
     derivative at each of its zeros in `[0, 1]` and as many zeros in `[0, 1]` as for `rc`; the
     same holds, with some `η`, for the field for `rc` and every real `ε` with `|ε - εc| < η`.
     By item 3, for `r ∈ (0, 1)` and `ε ∈ [0, 1]` the stable and unstable equilibria then
     alternate in the same order as for `rc` and `εc`.

Let `Pc` be an equilibrium for `rc ∈ (0, 1)` and `εc ∈ [0, 1]`. The next two statements are
   local: they describe the zeros of the field near `Pc`.
   * If `f'(Pc) ≠ 0`, there are `δ > 0` with `(Pc - δ, Pc + δ) ⊆ (0, 1)` and `η > 0` such that,
     for every real `r` with `|r - rc| < η`, the field for `r` and `εc` has exactly one zero in
     `(Pc - δ, Pc + δ)` and its derivative has the sign of `f'(Pc)` on that interval; the same
     holds, with some `δ` and `η`, for every real `ε` with `|ε - εc| < η` and the field for `rc`
     and `ε`.
   * If `f'(Pc) = 0` and `f''(Pc) ≠ 0`, there are `δ > 0` with `(Pc - δ, Pc + δ) ⊆ (0, 1)` and
     `η > 0` such that `Pc` is the only zero of `f` in `(Pc - δ, Pc + δ)` and, for every real `r`
     with `0 < |r - rc| < η`, the field for `r` and `εc` has there exactly two zeros, one on each
     side of `Pc` and with derivatives of opposite signs, when `(r - rc) f''(Pc) > 0`, and none
     when `(r - rc) f''(Pc) < 0`. If also `π'(Pc) ≠ 0`, the same holds for the field for `rc` and
     `ε`, with `(ε - εc) f''(Pc) π'(Pc)` in place of `(r - rc) f''(Pc)` and some `δ` and `η`.
5. If `π > 0` on `[0, p*)`, then for every `δ > 0` there is `r₀ ∈ (0, 1)` such that every
   equilibrium for every `0 < r < r₀` and `0 ≤ ε ≤ 1` lies in `(p* - δ, p*)`.

## Sources

- N. A. Balabanova and M. H. Duong, *Adaptive dynamics for individual payoff game-theoretic models of vaccination*, arXiv:2411.09519v3 (2024): eqs. (2.3) and (2.6) for `E` and `f`; Theorem 3.1 and Remark 3.3 for items 1 and 2, where the upper bound on `P₀` also involves `(π')⁻¹((1 - r) / ε)`; the paragraph after Lemma 3.4, for an equilibrium being Nash when deviating from it is a loss; Lemma 3.4 for item 3; Observation 4.1, Lemma 4.2, Observation 4.3 and Lemma 4.4 for item 4; Remark 3.2 for the limits and the absence of bounds independent of `r` and `ε`, where the limit as `r → 1` is given as `0`, and with `π > 0` on `[0, p*)` in place of the source's `0 < π < 1` on `[0, 1]`; Section 4.1 for the equilibria at `r = 1`, which solve `π(P) - 1 = ε π'(P) (1 - P)`. Standard; not stated in the cited source: the exponential decay estimate (Lyapunov's indirect method), the conditions `f'(Pc) ≠ 0`, `f''(Pc) ≠ 0` and `π'(Pc) ≠ 0` for persistence and saddle-node bifurcation, and the persistence of the number of equilibria when all are hyperbolic. Not stated in the cited source either: the comparison `E(P₀, P₀) < E(0, P₀)` and the points with `π'(P) = 0` in the diagram in `ε`.
