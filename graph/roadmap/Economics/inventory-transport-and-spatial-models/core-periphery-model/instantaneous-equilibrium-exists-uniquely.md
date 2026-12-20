# Existence, uniqueness and continuity of the instantaneous equilibrium

In [Krugman's core–periphery model](krugman-core-periphery-model.md), write $\phi = T^{1-\sigma} \in (0, 1)$ and $x = (1 - \mu)/(1 + \mu) \in (0, 1)$.

**Theorem.**

1. For every $\lambda \in [0, 1]$ the instantaneous equilibrium system has exactly one solution $(Y_1, Y_2, G_1, G_2, w_1, w_2)$ with $G_1, G_2, w_1, w_2 > 0$.
2. Each of these six variables is a continuous function of $\lambda$ on $[0, 1]$.
3. In this solution, for $\lambda \in [0, 1)$, the wage ratio $\omega = w_1/w_2$ is a zero in $(0, \infty)$ of

    $$H(\omega; \Lambda) = \sigma\ln\omega - \ln R\bigl(Y(\Lambda\omega), \Delta(\Lambda\omega^{1-\sigma})\bigr), \qquad \Lambda = \frac{\lambda}{1 - \lambda},$$

    where $R(Y, \Delta) = (Y + \phi\Delta)/(\phi Y + \Delta)$, $Y(u) = (u + x)/(1 + xu)$ and $\Delta(z) = (z + \phi)/(\phi z + 1)$.


## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)

## Proof depends on

- [Constant mobile expenditure in the core–periphery model](constant-mobile-expenditure.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.4, system (11), p. 210; Section 2.5, p. 210 ("the system in (11) can be viewed as providing an implicit solution for $v_1 - v_2$ as a function of $\lambda$", with the real wages written $v_j$ here); Section 2.6, p. 214 ("The model in (26) is identical to the model in (11)"); Appendix 1, proof of Lemma 2(a), pp. 230–231: the ratio form (51), with $w$ finite and positive, and "each endogenous variable in (51), viz. Y, Δ and w, is a continuous function of L (and of λ in turn)". Read in the published version.
