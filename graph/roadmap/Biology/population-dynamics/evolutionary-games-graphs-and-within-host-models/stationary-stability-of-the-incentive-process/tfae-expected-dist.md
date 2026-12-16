# ISS candidates and the expected next state

Let `p` be reproduction weights, and `a` a
population state with `N ≥ 1` individuals and population distribution `ā = a / N`, at which the
weights `p(ā)` add up to `1`. Then:
1. for the incentive process, `E(ā) = ((N - 1) / N) ā + p(ā) / N`;
2. for the incentive process, the following are equivalent: `ā = p(ā)`, that is, `a` is an ISS
   candidate; `E(ā) = ā`; and `D̂_d(E(ā), ā) = 0` for every `0 ≤ d ≤ 1`;
3. for the Wright–Fisher process, `E(ā) = p(ā)`;
4. for the Wright–Fisher process, the same three conditions are equivalent.

Here `E(ā)` is the one-step mean of the population distribution (`expectedDist`) and `D̂_d` is
`divergence d`.

Source's version: for the selection probabilities `reproductionProb φ M` of an incentive `φ`
and a mutation matrix `M`.

## Sources

- M. Harper and D. Fryer, "Stationary stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 3, Propositions 1 (the first form) and 2; the extension to any reproduction weights that add up to `1` is derived here.
