# Well-posedness and disease-free threshold of the immune-status-structured SIRS model

Barbarossa and Röst (2015), Theorems 1–4 and Propositions 1, 2, for model (M1) with
parameters `P` and population size `Nstar` satisfying `P.Assumptions Nstar`: `zmin < zmax`,
`β ≥ 0`, `γ > 0`, `d > 0`, `dI ≥ 0`; the birth rate `b` is `C¹` on `[0, ∞)` with values in
`[0, b₊]` there for some `b₊ > 0`, `b(0) = 0`, `Nstar > 0`, `b(N) > d N` for `0 < N < Nstar`,
`b(N) < d N` for `N > Nstar` and `b'(Nstar) < d`; the waning speed `g` is `C¹` and positive on
`[zmin, zmax]`; and the boosting kernel `p` satisfies `0 ≤ p z v ≤ 1` for
`zmin ≤ v ≤ z ≤ zmax`, is continuous on `{zmin ≤ v ≤ z < zmax}`, has `p zmax` of class `C¹` on
`[zmin, zmax]`, and `p zmax v + ∫_v^{zmax} p z v dz = 1` for `v ∈ [zmin, zmax]`. Then:
1. (Well-posedness.) For `S⁰ ≥ 0`, `I⁰ ≥ 0` and `ψ` integrable and nonnegative on
   `[zmin, zmax]`, with positive total population `S⁰ + I⁰ + ∫ ψ`, there is a weak solution
   (`IsWeakSolution`) with initial state `(S⁰, I⁰, ψ)` that stays nonnegative, and every weak
   solution with that initial state (`r(0) = ψ` almost everywhere) agrees with it at all times
   `t ≥ 0` (`r(t)` almost everywhere on `[zmin, zmax]`).
2. (Positive invariance.) Every weak solution whose initial state lies in the nonnegative cone
   (`IsNonneg`) stays in it at all times `t ≥ 0`.
3. (Disease-free equilibrium.) Every equilibrium (`IsEquilibrium`) `(S*, 0, r̄)` has
   `S* = Nstar` and `r̄ = 0` almost everywhere on `[zmin, zmax]`. (That `(Nstar, 0, 0)` is an
   equilibrium is `isEquilibrium_diseaseFree`, with `BirthRate.map_Nstar`.)
4. If `R0 P = β / (γ + d + dI) < 1`, the disease-free state is stable
   (`IsStableDiseaseFree`); if `R0 P > 1`, it is not.
5. If `tildeR0 P = β / (γ + d) < 1`, the disease-free state is globally asymptotically stable
   (`IsGloballyAsymptoticallyStableDiseaseFree`).

## Sources

- Barbarossa and Röst (2015), J. Math. Biol. 71, Sections 2–4.
