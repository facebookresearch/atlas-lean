# Hidden-Markov-model knockoffs for genotypes

If genotypes follow a hidden Markov model, exact model-X knockoffs can be sampled by drawing knockoff hidden states and emitting from the model, yielding finite-sample FDR control for conditional association.

Let $X=(X_1,\dots,X_p)$ follow a hidden Markov model with latent chain $H$ having known initial law, transition kernels and emission laws, let $Y$ be any response, and let the knockoff filter be applied with statistics having the flip-sign property.

**Theorem (Sesia, Sabatti and Candès, 2019).** Under the hypotheses above, sampling knockoff states $\tilde H$ from the sequential conditional-independent-pairs construction for the Markov chain $H$ given $H$, then $\tilde X_j\sim$ emission$(\cdot\mid\tilde H_j)$ independently, gives knockoffs satisfying

$$
(X,\tilde X)_{\mathrm{swap}(S)}\overset{d}{=}(X,\tilde X)\quad\text{for every }S\subseteq\{1,\dots,p\},
$$

so the knockoff+ filter controls the false discovery rate for the hypotheses $Y\perp X_j\mid X_{-j}$ at the nominal level.

## Depends on

None.

## Proof depends on

- [FDR control by knockoff+](../../../../Probability/hypothesis-testing/knockoff-filter/integral-false-discovery-proportion-knoc.md)
- [The Lander–Green forward recursion](../../family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/likelihood-eq-forward.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. HMM models for genotype sequences.
2. Sequential conditional-independent-pairs construction for Markov chains.
3. Exchangeability of HMM knockoffs and FDR control.

## Sources

- [M. Sesia, C. Sabatti and E. J. Candes, *Gene hunting with hidden Markov model knockoffs*, Biometrika 106 (2019), 1-18](https://doi.org/10.1093/biomet/asy033)
