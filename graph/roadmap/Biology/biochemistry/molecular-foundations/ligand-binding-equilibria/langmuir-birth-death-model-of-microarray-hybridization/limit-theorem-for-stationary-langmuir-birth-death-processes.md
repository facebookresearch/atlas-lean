# Limit theorem for stationary distributions of Langmuir birth–death processes

For each integer $N \ge 1$ and $i \in \{1, 2, 3\}$, let $X_N^{(i)}$ follow the unique stationary distribution of the [Langmuir birth–death process](langmuir-birth-death-process-and-lig-distribution.md) $M_i$ on $\{0, \dots, N\}$ with rate constants $c_1, c_2, c_3 > 0$, and set

$$
a = \frac{c_1}{c_3}, \qquad b = \frac{c_1 + c_2}{c_3}, \qquad Y_N^{(i)} = \frac{X_N^{(i)}}{N}.
$$

Since $c_1, c_2, c_3 > 0$, the parameters satisfy $0 < a < b$ and $b - a = c_2 / c_3 > 0$.

**Theorem.** As $N \to \infty$, $Y_N^{(i)} \xrightarrow{\mathcal{D}} \mathcal{Z}_i$ in distribution for $i = 1, 2, 3$, where

1. $\mathcal{Z}_1 \sim LIG(a, b)$ (the [saturated gamma mixture law](../../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/truncated-gamma-mixtures/law.md));
2. $1 - \mathcal{Z}_2 \sim LIG(b - a, b)$;
3. $\mathcal{Z}_3 \sim \mathrm{Beta}(a,\, b - a)$.

In every case the limiting mean equals the deterministic Langmuir steady state $c_1/(c_1 + c_2) = a/b$.

## Depends on

- [Langmuir birth–death process](langmuir-birth-death-process-and-lig-distribution.md)
- [Law](../../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/truncated-gamma-mixtures/law.md)
- [Stationary law of a finite birth–death chain](../../../../../Probability/markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md)

## Proof depends on

- [Stationary law of a finite birth–death chain](../../../../../Probability/markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md)
- [Moment recursion of the saturated gamma mixture](../../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/truncated-gamma-mixtures/moment-succ.md)
- [Moments of the saturated gamma mixture law](../../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/truncated-gamma-mixtures/integral-pow-law.md)
- [Gamma-sum asymptotic for Langmuir birth–death weights](gamma-sum-asymptotic-for-langmuir-birth-death-weights.md)

## Sources

- Grzegorz A. Rempala and Iwona Pawlikowska, "Limit theorems for hybridization reactions on oligonucleotide microarrays", *Journal of Multivariate Analysis* 99(9) (2008), 2082–2095, <https://doi.org/10.1016/j.jmva.2008.02.014>; section and theorem locators verified in the authors' manuscript arXiv:0802.1192v1 (2008), Section 3 (Theorem 1 and its proof), <https://doi.org/10.48550/arXiv.0802.1192>.
