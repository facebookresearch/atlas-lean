# Aggregation with markups

**Theorem.** In a [production network with markups](production-network-with-markups.md), suppose equilibrium output $Y$ and the factor income shares $\Lambda_f$ are differentiable in $(\log A, \log \mu)$ near an equilibrium $(A, \mu)$. Then, at that equilibrium, for every producer $k$,

$$\frac{\partial \log Y}{\partial \log A_k} = \tilde\lambda_k - \sum_f \tilde\Lambda_f\, \frac{\partial \log \Lambda_f}{\partial \log A_k}, \qquad \frac{\partial \log Y}{\partial \log \mu_k} = -\tilde\lambda_k - \sum_f \tilde\Lambda_f\, \frac{\partial \log \Lambda_f}{\partial \log \mu_k}.$$

Moreover, the change in output splits into a pure technology effect $\tilde\lambda^{\top} d\log A$, holding fixed the shares of each producer's output used by each user, and a change in allocative efficiency, $-\tilde\lambda^{\top} d\log\mu - \tilde\Lambda^{\top} d\log \Lambda$.

## Depends on

- [Production network with markups](production-network-with-markups.md)

## Proof depends on

None.

## Proof sketch

A proof must write out:

- the output function $Y(A, X)$ of an admissible allocation matrix $X$ (shares of each producer's output used by each user), and its derivative in $\log A$ at fixed $X$, which is $\tilde\lambda$;
- the log-linearized price system

    $$d \log p = \tilde\Psi(d \log \mu - d \log A) + \tilde\Psi_{(F)}\, d \log w$$

    from markup pricing and Shephard's lemma, with the factor wages entering through the cost-based Leontief inverse;

- the aggregation step: real GDP is nominal GDP deflated by the final-demand price index, nominal GDP is $\sum_f w_f L_f/\sum_f \Lambda_f$ with fixed factor supplies, and the price changes of the factors enter through $\tilde\Lambda$, which gives the $-\tilde\Lambda^{\top} d\log\Lambda$ term;
- the regularity assumptions under which the equilibrium is locally unique and differentiable.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 2.3, Theorem 1, equations (2)–(4). Locators are to the revised working paper (NBER Working Paper 24007, revised October 2020), whose text was read; the published numbering was not checked. Pages 13–14.
