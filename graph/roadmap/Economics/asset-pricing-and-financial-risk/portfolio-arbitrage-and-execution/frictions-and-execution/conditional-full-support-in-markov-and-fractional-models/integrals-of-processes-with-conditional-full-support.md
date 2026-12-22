# Integrals of processes with conditional full support

Let $(X_t)_{t \in [0, T]}$ be a real continuous adapted process such that for every $t \in [0, T)$ the support of a [regular conditional distribution](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) of $X|_{[t, T]}$ given $\mathcal F_t$ is almost surely the set $C_{X_t}[t, T]$ of all real continuous paths on $[t, T]$ starting at $X_t$. Then:

1. $Y_t = \int_0^t X_s\, ds$ satisfies the same condition;
2. $S_t = \exp(Y_t)$ has [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md) and continuously differentiable paths.

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Expansion

A proof of part 1 must establish: assuming a tube of paths around $f_\omega$ has conditional probability zero on a set of positive probability, a measurable choice of $f_\omega$, continuously differentiable and $\mathcal F_t$-measurable with $f'_\omega(t) = X_t$, with the selection theorem used stated precisely on its own page; and the contradiction obtained by integrating a tube around $f'_\omega$ for $X$. Part 2 is the remark after the lemma; it follows from part 1 because $\exp$ maps the paths starting at $y$ homeomorphically onto the positive paths starting at $e^y$. Both parts need to be written out. Until these are in place, this page is not ready.

- Prove that if $Y$ fails the condition, there are $t < T$ and $B \in \mathcal F_t$ with $P(B) > 0$ such that for every $\omega \in B$ there are $f_\omega \in C_{Y_t}[t, T]$ and $\eta > 0$ for which the $\mathcal F_t$-conditional law of $Y|_{[t, T]}$ gives the set $\{g : \sup_{s \in [t, T]} |f_\omega(s) - g(s)| < \eta\}$ measure zero (stated without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Lemma 4.5, p. 25).
- Prove that $f_\omega$ can be chosen continuously differentiable in $s$ and $\mathcal F_t$-measurable in $\omega$, with $f'_\omega(t) = X_t$ almost surely (stated without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Lemma 4.5, p. 25).
- Prove that $P\big(\sup_{s \in [t, T]} |X_s - f'_\omega(s)| < \eta/(T - t) \mid \mathcal F_t\big) > 0$ almost surely on $B$ (stated without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Lemma 4.5, p. 25).
- Prove that $P\big(\sup_{s \in [t, T]} |Y_s - Y_t - f_\omega(s) + f_\omega(t)| < \eta \mid \mathcal F_t\big) > 0$ almost surely on $B$ (stated without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Lemma 4.5, p. 25).
- Prove that if a continuous adapted process $Y$ satisfies the condition, then $\exp(Y)$ has conditional full support (stated without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, paragraph after Lemma 4.5, p. 25).

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.3, Lemma 4.5 and its proof, and the paragraph after it.
- arXiv:0803.4416v1 (2008), read; published as P. Guasoni, M. Rásonyi and W. Schachermayer, *The Annals of Applied Probability* 18(2):491–520, 2008. The step locators follow this version.
