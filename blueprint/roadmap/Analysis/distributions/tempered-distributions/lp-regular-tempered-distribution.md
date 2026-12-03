# Lp functions embed as regular tempered distributions

For n≥1 and 1≤p≤infinity, i_p:Lp(R^n,C)→S_prime(R^n,C), i_p(f)(phi)=integral f(x)phi(x) dx, is an injective continuous complex-linear map into the pointwise tempered-distribution topology. No conjugation is used in this distribution pairing.

## Proof sketch

Hölder bounds each test evaluation by||f||p||phi||p_prime, and Schwartz functions lie in every Lp_prime, including the two endpoint exponents. Thus the map is continuous for pointwise convergence. If all evaluations vanish, evaluate on smooth compactly supported real tests and use the locally integrable fundamental lemma to obtain f=0 almost everywhere. These are exactly the pinned embedding and kernel-zero proofs.

## Depends on

- [Tempered distributions with the native pointwise topology](tempered-distribution.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, TemperedDistribution and its pointwise topology, regular Lp embeddings and Fourier operator — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean), MeasureTheory.Lp.toTemperedDistributionCLM, toTemperedDistribution_apply and ker_toTemperedDistributionCLM_eq_bot, lines160–226.
