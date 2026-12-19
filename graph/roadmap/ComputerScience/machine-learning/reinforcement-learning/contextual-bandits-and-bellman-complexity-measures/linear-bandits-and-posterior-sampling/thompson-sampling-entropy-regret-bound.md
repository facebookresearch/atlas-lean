# Bayesian regret of Thompson sampling from an information ratio bound

Run Thompson sampling in the Bayesian regret setting with a nonempty finite action set and reward range of width at most one. Write $\Delta_t$ and $g_t$ for the expected regret and information gain in round $t$ under the posterior before that round. Let $T$ be a positive integer and $\Gamma\ge 0$ a finite constant. Suppose that for each $1\le t\le T$ the information ratio is at most $\Gamma$ almost surely, in the form $\Delta_t^2\le\Gamma g_t$.

Then the Bayesian regret satisfies

$$
B_T(\pi^{\mathrm{TS}})\le \sqrt{\Gamma\,H(A^*)\,T},
$$

where $H(A^*)$ is the Shannon entropy of the **prior** law of the optimal action in nats, with zero-mass terms contributing zero.

## Expansion

- Establish the chain rule of Fact 5 for the finite target $A^*$ and the history of action-observation pairs, including continuous observations; [Chain rule for mutual information](../../../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md) covers only finite alphabets.
- Isolate the bound $\sum_{t=1}^T\mathbb E[g_t]\le H(A^*)$ on total expected information gain.
- State the regret specialisations for finite actions, full information and linear bandits, retaining the prior entropy before using [Entropy is at most the logarithm of the alphabet size](../../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md) in nats.

## Depends on

- [Bayesian regret with partial feedback](bayesian-regret-with-partial-feedback.md)
- [Information ratio of Thompson sampling](thompson-sampling-information-ratio.md)
- [Shannon entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Entropy in nats and entropy in bits](../../../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Conditional entropy of a finite observation given a sub-$\sigma$-algebra](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/quantized-conditional-entropy.md): for the finite action, converting bits to nats.
- [Conditional Mutual Information](../../../../../InformationTheory/entropy-and-mutual-information/measure-theoretic-conditional-mutual-information/conditional-mutual-information.md)

## Sources

- D. Russo and B. Van Roy, [*An Information-Theoretic Analysis of Thompson Sampling*](https://jmlr.org/papers/volume17/14-087/14-087.pdf), Journal of Machine Learning Research 17(68), 1-30 (2016), §3, Facts 1, 3 and 5, pp. 8-9; §3.1, p. 10; §5, Proposition 1 and proof, pp. 12-13; for the specialisations, §§6.3-6.5, pp. 16, 17 and 19.
