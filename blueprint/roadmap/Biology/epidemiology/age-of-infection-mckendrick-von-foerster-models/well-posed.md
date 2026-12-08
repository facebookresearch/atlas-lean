# Well-posedness of the nonlocal age-structured SIR model with age- or time-targeted vaccination

**Well-posedness of the nonlocal age-structured SIR model with age- or time-targeted
vaccination** (Colombo and Garavello 2019, Theorems 2.1 and 2.2). Let `T > 0`. Let the rates `m`
satisfy their hypotheses (λ) and (dr): `TransmissionBounds Λinf ΛL` for the kernel `λ`,
and `RateBounds T Rinf RL R1` for each of `d_S, d_I, d_R, r_I`. Assume moreover `λ(a, a') ≥ 0`
for `a, a' ≥ 0` and `d_S, d_I, d_R, r_I ≥ 0` on `[0, T] × [0, ∞)`. Let the inflows `S_b, I_b, R_b`
at age `0` be nonnegative, integrable and of bounded variation on `[0, T]` (`IsInflow T`). Then:

* **age-targeted policy.** For all vaccination ages `0 < ā₀ < ⋯ < ā_{N-1}`:
  * for all initial profiles `S₀, I₀, R₀` that are nonnegative, integrable and of bounded
    variation on `[0, ∞)` (`IsInitialProfile`), and every control `η` with values in `[0, 1]` and
    of bounded variation on `[0, T]` (`IsAgeControl T`), there is a solution `(S, I, R)`
    (`IsAgeTargetedSolution`) with `S, I, R ∈ C^{0,1}([0, T]; L¹([0, ∞)))`, that is
    `‖S(t) - S(t')‖_{L¹} + ‖I(t) - I(t')‖_{L¹} + ‖R(t) - R(t')‖_{L¹} ≤ L |t - t'|` on `[0, T]` for
    some `L`, and
    `S, I, R ≥ 0` on `[0, T] × [0, ∞)`, and every solution agrees with it, for every
    `t ∈ [0, T]`, at almost every age `a ≥ 0`;
  * for every `K` there is `L` such that for all initial profiles `S₀, I₀, R₀, S₀', I₀', R₀'` with
    `L¹` norms and total variations at most `K`, all controls `η, η'` whose components have total
    variations at most `K` on `[0, T]`, all solutions `(S, I, R)` and `(S', I', R')` for
    `(S₀, I₀, R₀, η)` and `(S₀', I₀', R₀', η')`, every `ε` with `|η_j - η'_j| ≤ ε` almost
    everywhere on `[0, T]` for every `j`, and every `t ∈ [0, T]`,
    `‖(S, I, R)(t) - (S', I', R')(t)‖_{L¹} ≤ L (‖(S₀, I₀, R₀) - (S₀', I₀', R₀')‖_{L¹} + ε)`;
* **time-targeted policy.** For all campaign times `0 < t̄₀ < ⋯ < t̄_{N-1} ≤ T`, the same holds
  with controls `ν` with values in `[0, 1]` and of bounded variation on `[0, ∞)`
  (`IsTimeControl`), solutions `IsTimeTargetedSolution`, total variations of the controls taken
  on `[0, ∞)`, `|ν_k - ν'_k| ≤ ε` almost everywhere on `[0, ∞)`, and with `S, I, R` Lipschitz
  continuous in time in `L¹([0, ∞))` on each slab between consecutive campaign times
  (`slab T times k`) instead of on `[0, T]`.

Here `‖·‖_{L¹}` is the norm of `L¹([0, ∞))` (`eLpNorm · 1 (volume.restrict (Ici 0))`), and
`‖(S, I, R)‖_{L¹} = ‖S‖_{L¹} + ‖I‖_{L¹} + ‖R‖_{L¹}`.

Colombo and Garavello print the conclusion under (λ) and (dr) alone, and assert
`C^{0,1}([0, T]; L¹)` for the time-targeted policy too; their proofs give the statement above.

## Sources

- R. M. Colombo and M. Garavello, *Well posedness and control in a nonlocal SIR model*, Appl. Math. Optim. 84 (2021), 737–771; arXiv:1910.07389, Theorems 2.1 and 2.2.
