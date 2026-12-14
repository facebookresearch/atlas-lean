# Profits in terms of supplier and consumer centrality

**Theorem.** In a general equilibrium of a [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md), with $P_c$ the household's ideal price index, $C$ its consumption, and $p_i$, $y_i$ industry $i$'s ideal price index and composite output:

1. $\tilde\beta_i = p_i^{\sigma} y_i/(P_c^{\sigma} C)$;
2. $\tilde\alpha_i = (p_i/w)^{1-\sigma}$;
3. the profit of each firm $i$ in industry $k$ is

    $$\pi(k, i) = \frac{\mu_k - 1}{\mu_k}\,\frac{1}{M_k}\, P_c C\,\Bigl(\frac{w}{P_c}\Bigr)^{1-\sigma}\tilde\beta_k\,\tilde\alpha_k - w f_k.$$

In particular, industry $k$'s share of sales in nominal GDP is $(w/P_c)^{1-\sigma}\tilde\beta_k\tilde\alpha_k$.

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

- [Shephard's lemma](../../../consumer-theory/shephard-s-lemma/has-fderiv-at-expenditure-eq-of-is-hicks.md)

## Proof sketch

A proof must:

- obtain the conditional input demands as the price gradients of the unit cost, by [Shephard's lemma](../../../consumer-theory/shephard-s-lemma/has-fderiv-at-expenditure-eq-of-is-hicks.md) applied with the production function in place of the utility $u$, output target $1$ in place of $\bar u$, and input set $X = \mathbb{R}^n_{\ge 0}$; the bounded-below condition holds because input prices are positive and inputs nonnegative, and the cost-minimizing bundle and the differentiability of the unit cost at the prices must be checked; this gives the CES demand for each variety and industry composite, $x(k, l) \propto \omega_{kl}(p_l/\text{unit cost}_k)^{-\sigma}y_k$ with the markup between price and unit cost, and the industry price index from symmetric variety prices, $p_i = M_i^{\text{exponent}}\, p(i, \cdot)$, which produces $\tilde M_i$;
- write the price system

    $$p^{1-\sigma} = \mu^{1-\sigma}\tilde M^{\sigma-1}(\alpha\circ z^{\sigma-1} + \Omega\, p^{1-\sigma})$$

    with $w = 1$, whose solution gives part 2;

- write the market-clearing system for $p^{\sigma}y$, whose solution gives part 1;
- compute variable profits as the fraction $1 - 1/\mu_k$ of sales, split evenly among the $M_k$ symmetric firms.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 3, Lemma 3.1, Lemma 3.4 and Theorem 3.5, with proofs in Appendix A. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose text was read; its numbering differs from the published article, which was not checked; the published wording may differ. Pages 10–13.
