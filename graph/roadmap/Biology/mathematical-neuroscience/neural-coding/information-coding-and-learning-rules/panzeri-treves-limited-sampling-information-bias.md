# Panzeri-Treves analytic limited-sampling bias of information estimates

Plug-in estimates of mutual information from i.i.d. stimulus-response samples with finite support have an explicit leading bias, set by the numbers of positive-probability responses per stimulus and overall; it is upward when there are at least two stimuli and two responses and every stimulus can produce every response.

Let stimulus-response pairs $(s_l, r_l)$, $l = 1, \dots, N$, be i.i.d. with a joint law $P(s, r)$ on finite sets $\mathcal S \times \mathcal R$ with $P(s) > 0$ for all $s$. Let $\hat I_N = \hat H(S) + \hat H(R) - \hat H(S, R)$ be the plug-in estimate computed from empirical frequencies (with $0 \log 0 = 0$, logarithms base 2), let $\tilde R_s = |\{r : P(r \mid s) > 0\}|$ and $\tilde R = |\{r : P(r) > 0\}|$.

**Theorem (Panzeri and Treves, 1996).** Under the hypotheses above, as $N \to \infty$

$$
\mathbb{E}\big[\hat I_N\big] - I(S; R) = \frac{1}{2 N \ln 2}\Big[\sum_{s \in \mathcal S} \big(\tilde R_s - 1\big) - \big(\tilde R - 1\big)\Big] + O\big(N^{-2}\big) .
$$

Here $\tilde R_s$ and $\tilde R$ count response values of positive probability, not the bins occupied in a particular sample. The formula follows from the expansion $\mathbb{E}\hat H = H - (\tilde k - 1)/(2 N \ln 2) + O(N^{-2})$ of the plug-in entropy of a law with $\tilde k$ positive cells, applied to the three entropies, since the joint law has $\sum_s \tilde R_s$ positive cells. The sign of the leading term depends on the support: it is positive when each response value of positive probability can occur under every stimulus ($\tilde R_s = \tilde R$ for all $s$, with at least two stimuli and $\tilde R \ge 2$), the typical case for noisy neurons, and it can be negative, as for a deterministic response $R = S$ with a fair binary stimulus, where the coefficient is $-1/(2N\ln 2)$. Subtracting the leading term gives a first-order bias correction for information estimates from spike trains.

## Depends on

None.

## Proof depends on

- [Mutual information in terms of entropies](../../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-eq.md)
- [Shannon entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Delta method](../../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Plug-in entropy and mutual information estimators and their expression through three entropies.
2. Second-order Taylor expansion of the plug-in entropy under multinomial sampling and the O(1/N) bias.
3. Combination of the three expansions into the bias of the information estimate, and its use as a correction.

## Sources

- [S. Panzeri and A. Treves, *Analytical estimates of limited sampling biases in different information measures*, Network: Comput. Neural Syst. 7 (1996), 87-107](https://doi.org/10.1080/0954898X.1996.11978656)
- [A. Treves and S. Panzeri, *The upward bias in measures of information derived from limited data samples*, Neural Comput. 7 (1995), 399-407](https://doi.org/10.1162/neco.1995.7.2.399)
