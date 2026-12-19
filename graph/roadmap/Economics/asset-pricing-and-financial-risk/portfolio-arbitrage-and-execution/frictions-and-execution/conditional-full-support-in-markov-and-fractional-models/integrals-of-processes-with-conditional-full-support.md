# Integrals of processes with conditional full support

Let $(X_t)_{t \in [0, T]}$ be a real continuous adapted process such that for every $t \in [0, T)$ the support of a [regular conditional distribution](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) of $X|_{[t, T]}$ given $\mathcal F_t$ is almost surely the set $C_{X_t}[t, T]$ of all real continuous paths on $[t, T]$ starting at $X_t$. Then:

1. $Y_t = \int_0^t X_s\, ds$ satisfies the same condition;
2. $S_t = \exp(Y_t)$ has [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md) and continuously differentiable paths.

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Positive conditional tube probabilities pass through integration](positive-conditional-tube-probabilities-pass-through-integration.md)

## Expansion


The [conditional tube comparison](positive-conditional-tube-probabilities-pass-through-integration.md) gives the contradiction in part 1 once a zero-mass tube has an $\mathcal F_t$-measurable continuously differentiable center $f$ with $f(t)=Y_t$ and $f'(t)=X_t$. The remaining step in Lemma 4.5 is to justify the smooth approximation with the prescribed initial derivative and the measurable choice of the center. Part 2 still needs the conditional-support argument under the exponential homeomorphism and the path differentiability argument (Section 4.3, paragraph after Lemma 4.5, p. 515).

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.3, Lemma 4.5 and its proof, and the paragraph after it.
