# Linear-time likelihood and posterior FDR control for somatic variant calls

For `k` healthy
and `l` tumour read pairs (`ReadPair`), strand-overlap probability `q₁`, purity `α` and strand bias
`β`:

1. (Theorem 3, Eq. 1) for all `θh, θc`, the likelihood `L(θh, θc, β | Z^h, Z^t)` equals the sum
   over all `4 ^ (k + l)` latent configurations of the joint likelihood of the read pairs and their
   latent indicators, and is the product of the three-term read factors;
2. (Theorem 1, Corollary 1) for all `θh, θc`, `likelihoodTerm` evaluates `L` with exactly
   `14 k + 22 l + 1` arithmetic operations;
3. (Theorem 2) under the hypotheses of `likelihood_logConcave` (`q₁ ∈ [0, 1]`, `α ∈ (0, 1]`,
   `θh ∈ [0, 1]`, positive healthy-sample likelihood, nonempty `I`, and a tumour read pair with
   `π > 0`, `τ > 0`, `p s(β) ≠ a / 3`), `log L` is strictly concave in `θc` on the interval `I`,
   `L` is log-concave on `[0, 1]`, and `L` has a unique maximizer `θ̂c ∈ [0, 1]`;
4. (FDR control) for every probability measure `μ` (the posterior law) on a measurable space `Ω`
   and every `H0 : Ω → Finset (Fin m)` (the set of calls among `m` calls that are not somatic
   tumour variants) such that each event `{i ∈ H0}` is measurable, with `p i = μ {i ∉ H0}`: the
   posterior expectation of the false discovery proportion of every call set `C` is
   `FDR(C) = (1 / |C|) ∑_{i ∈ C} (1 - p i)`, with `FDR(∅) = 0`; and if moreover the calls are
   sorted by `p` decreasing and `γ ≥ 0`, the longest prefix whose running mean of `1 - p i` is at
   most `γ` has `FDR ≤ γ`, and every call set with `FDR ≤ γ` has at most as many calls.

## Sources

- Köster et al., Genome Biology 21 (2020), 98, "Foundation of the approach" (Eq. 1, Theorem 1, Theorem 2, "False discovery rate control") and Methods ("Statements", Theorem 3, Eqs. 37–39, Corollary 1).
