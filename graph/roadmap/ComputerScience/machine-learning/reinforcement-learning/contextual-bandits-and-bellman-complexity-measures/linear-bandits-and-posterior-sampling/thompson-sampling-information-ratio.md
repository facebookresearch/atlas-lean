# Information ratio of Thompson sampling

In the setting of Bayesian regret with partial feedback, let $P_t$ and $\mathbb E_t$ denote probability and expectation given the history $\mathcal F_t$ before round $t$. **Thompson sampling** is the policy $\pi^{\mathrm{TS}}$ that uses fresh randomization to match the posterior probabilities of the optimal action:

$$
\pi^{\mathrm{TS}}_t(a)=P_t(A_t=a)=P_t(A^*=a)\qquad(a\in\mathcal A).
$$

Write $I_t(X;Y)$ for the mutual information of $X$ and $Y$ under the realised posterior $P_t$, in nats: the relative entropy of their joint law from the product of their marginals. Define the expected one-round regret and information gain by

$$
\Delta_t=\mathbb E_t[R(Y_{t,A^*})-R(Y_{t,A_t})],\qquad
g_t=I_t(A^*;(A_t,Y_{t,A_t})).
$$

The **information ratio** is $\Gamma_t=\Delta_t^2/g_t$ when $g_t>0$. For a finite $c\ge 0$, write the bound $\Gamma_t\le c$ in the form $\Delta_t^2\le c\,g_t$. At zero gain this requires $\Delta_t=0$ and involves no division.

## Depends on

- [Bayesian regret with partial feedback](bayesian-regret-with-partial-feedback.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Regular conditional distribution (measure-valued family)](../../../../../Probability/foundations/regular-conditional-distributions/regular-conditional-distribution.md)
- [Mutual information of a joint probability measure](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md): the value in bits is multiplied by $\ln 2$ here.
- [Relative entropy of measures](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

None.

## Sources

- D. Russo and B. Van Roy, [*An Information-Theoretic Analysis of Thompson Sampling*](https://jmlr.org/papers/volume17/14-087/14-087.pdf), Journal of Machine Learning Research 17(68), 1-30 (2016), §2, pp. 6-7; §3, (5)-(6), pp. 8-9; §3.1, p. 10; §4, p. 11; §5, p. 12, and the numerator bounds in §§6.3-6.5, pp. 16-18.
