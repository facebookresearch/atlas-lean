# Global weak solutions of the go-or-grow model under small repellence

**Global weak solutions of the go-or-grow model under small repellence** (Kolbe,
Sfakianakis, Stinner, Surulescu and Lenz, Theorem 3.2 with Lemma 3.4). Let `1 ≤ n ≤ 3`, let
`Ω ⊆ ℝⁿ` be a bounded smooth domain with defining function `ρ` (`IsSmoothBoundedDomain`), let
`P` be positive parameters (`Parameters`), and let the diffusivity `D` satisfy assumption (3.5)
(`DiffusivityAssumption`). Let `m₀`, `p₀`, `v₀` be initial data (`InitialData`, hypothesis
(3.4)), let `θ > max {2, n}`, and let `m₀ε`, `p₀ε`, `v₀ε` be approximating families of these
data (`ApproxData`, (3.10)–(3.11)) whose values `p₀ε ε x` and `v₀ε ε x` (`ε ∈ (0, 1)`,
`x ∈ Ω`) and masses `∫_Ω m₀ε ε` (`ε ∈ (0, 1)`) form sets bounded above. Write
`A = pBound P Ω p₀ε`, `L = vBound Ω v₀ε` and `B = massBound P Ω p₀ε m₀ε`. Let `C₂ > 0` satisfy
`C₂ ≤ D m p v` for all `m ≥ 0`, `p ∈ [0, A]` and `v ∈ [0, L]`, and let `c₂ < 4γC₂/(μA²)`.
Then:

* there is a global weak solution `(m, p, v)` (`IsGlobalWeakSolution`, Definition 3.1) with
  `m ∈ L^∞((0, ∞); L¹(Ω))` (for some `K`, almost every `t > 0` has `m(·, t) ∈ L¹(Ω)` with
  `∫_Ω |m(·, t)| ≤ K`) and `p, v ∈ L^∞(Ω × (0, ∞))`;
* for every `ε ∈ (0, 1)`, every classical solution `(m, p, v)` of the regularized problem
  (3.9) with initial data `m₀ε ε`, `p₀ε ε`, `v₀ε ε` (`IsClassicalSolutionReg`, with exponent
  `θ` and regularization `ε`) that is positive on `Ω̄ × [0, ∞)` satisfies, for every `t ≥ 0`,
  `p(x, t) ≤ A` and `v(x, t) ≤ L` for all `x ∈ Ω̄`, and `∫_Ω m(·, t) ≤ B`.

## Sources

- N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies repellence", arXiv:2005.01444 (2020), Section 3, Theorem 3.2 and Lemma 3.4 ((3.13)–(3.15)).
