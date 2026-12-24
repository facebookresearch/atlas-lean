# Absolute mean of the boundary logarithm for roots on the circle

Let $P(z)=\prod_{j=1}^N(z-e^{i\theta_j})$ with $N\ge1$ and $\theta_j\in\mathbb R$. Interpret $\log |P(e^{it})|$ as zero at root angles. For the positive logarithmic mean $h(P)$,

$$
\frac{1}{2\pi}\int_0^{2\pi}\left|\log |P(e^{it})|\right|\,dt=2h(P).
$$

## Depends on

- [The positive logarithmic mean of a monic polynomial](positive-logarithmic-mean.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Jensen's formula](../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md) in the version allowing zeros on the boundary of the disk.
- Circle integrability of the logarithm of the modulus and the identity $|x|=2\max(0,x)-x$.

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §4, proof of Lemma 4, (7), p. 7. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
- Mathlib: [MeromorphicOn.circleIntegrable_log_norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrability/Log.lean#L119 "MeromorphicOn.circleIntegrable_log_norm") for the integrability input.
