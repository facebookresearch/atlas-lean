# Lemma 12 for value laws

**Lemma 12 for value laws** (Jin, Lu, Qi, Tang and Xiao, Appendix C.5). Let bidders
`0, …, n` have independent values with probability laws `μ i`. Let the special buyer `0` have
left CDF `Pr[V₀ < p] = p / (p + r₀)` for `p > 0`, with `r₀ ≥ 0`. Let the ordinary buyers have
laws supported on `[0, ∞)` with raw revenue curves `rᵢ` concave on `(0, 1]`; write `rᵢ(0+)`
for their limits as `q ↓ 0`. Assume
that `r₀` plus the sum of the ordinary buyers’ endpoints is `1`. For each ordinary buyer with
`rᵢ(0+) > 0`, assume the chord version of Lemma 6: some `u ∈ (0, 1]` satisfies
`(rᵢ(u) - rᵢ(0+))/u > 1 + r₀`. If every finite real price `p > 1` earns expected receipt at
most `1` under the product of these laws (ties buy), then `1/√3 < r₀`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous pricing", STOC 2019, arXiv:1811.00763v1, Lemma 12 and Appendix C.5. In a feasible instance of (P0), if the endpoint revenues sum to one and each ordinary buyer with `rᵢ(0) > 0` has right derivative `∂₊rᵢ(0) > 1 + r₀(0)`, the paper concludes `r₀(0) > 1/√3`. Its endpoints are `rᵢ(0) = lim_{p→∞} p (1 - Fᵢ(p))`; its pricing constraint includes the limiting price at infinity. The theorem here uses a finite chord for each positive ordinary endpoint and a receipt cap only at finite real `p > 1`. It does not identify the two sets of hypotheses.
