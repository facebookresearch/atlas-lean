# Exponential fractional Brownian motion has conditional full support

Let $X$ be a fractional Brownian motion with Hurst parameter $H \in (0, 1)$, that is, a centered Gaussian process with continuous paths and covariance $\frac12 (t^{2H} + s^{2H} - |t - s|^{2H})$, let $\sigma \ne 0$ and let $f : [0, T] \to \mathbb R$ be continuous. Then $S_t = \exp(\sigma X_t + f(t))$, $t \in [0, T]$, has [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md) with respect to its natural filtration, made right-continuous and complete.

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)

## Proof depends on

- [Dense range of a weighted Riemann–Liouville operator](dense-range-of-weighted-riemann-liouville-operators.md)

## Expansion

A proof must establish: the reduction of the claim to full support of the conditional law of $X|_{[v, T]}$ given $\mathcal F_v$ on the paths starting at $X_v$; the representation $X_t = \int_0^t K_H(t, s)\, dW_s$ for a Brownian motion $W$ generating the same filtration (Decreusefond and Üstünel, *Potential Analysis* 10 (1999), Corollary 3.1), so that conditionally on $\mathcal F_v$ the process is Gaussian with a deterministic covariance; that the support of a continuous Gaussian process is the closure of its reproducing kernel Hilbert space (Kallianpur (1971), Theorem 3); the factorization of $K_H$ through fractional integrals (Decreusefond and Üstünel, Theorem 2.1); and the density of the reproducing kernel Hilbert space, which for $H < 1/2$ follows from the linked lemma applied twice and for $H \ge 1/2$ needs its own argument. Each of the three cited results needs its own page, linked here. Until these are in place, this page is not ready.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.2, Proposition 4.2 and its proof, with Lemmas 4.3 and 4.4.
