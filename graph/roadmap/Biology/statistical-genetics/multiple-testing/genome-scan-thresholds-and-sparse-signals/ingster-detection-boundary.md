# Ingster's detection boundary for sparse normal mixtures

For detecting a sparse normal mixture with non-null fraction $n^{-\beta}$ and signal $\sqrt{2r\log n}$, consistent testing is possible when $r>\rho^\ast(\beta)$ and impossible when $r<\rho^\ast(\beta)$, for an explicit boundary curve $\rho^\ast$.

Let $X_1,\dots,X_n$ be independent with $H_0:X_i\sim N(0,1)$ versus $H_1:X_i\sim(1-\varepsilon_n)N(0,1)+\varepsilon_nN(\mu_n,1)$, where $\varepsilon_n=n^{-\beta}$ with $\beta\in(\tfrac12,1)$ and $\mu_n=\sqrt{2r\log n}$ with $r\in(0,1)$.

**Theorem (Ingster, 1997).** Under the hypotheses above, with

$$
\rho^\ast(\beta)=\begin{cases}\beta-\tfrac12, & \tfrac12<\beta\le\tfrac34,\\ (1-\sqrt{1-\beta})^2, & \tfrac34<\beta<1,\end{cases}
$$

if $r>\rho^\ast(\beta)$ the likelihood ratio test has type I plus type II error tending to $0$, while if $r<\rho^\ast(\beta)$ every test has sum of errors tending to $1$.

## Depends on

None.

## Proof depends on

- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)
- [Two-groups model](../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/two-groups-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Sparse mixture model and calibration.
2. Likelihood ratio asymptotics and the lower bound.
3. Achievability and the boundary curve rho*.

## Sources

- Yu. I. Ingster, *Some problems of hypothesis testing leading to infinitely divisible distributions*, Mathematical Methods of Statistics 6 (1997), 47-69.
- [D. Donoho and J. Jin, *Higher criticism for detecting sparse heterogeneous mixtures*, Annals of Statistics 32 (2004), 962-994](https://doi.org/10.1214/009053604000000265)
