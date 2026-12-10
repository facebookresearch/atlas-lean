# Competitive networks are equivalent to reweighted household demand

Consider the competitive limit of a [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md): no fixed costs, perfect substitutes within industries, a unit mass of firms in each industry and no markups. So $M = \tilde M = \mu = I$, and the supplier centrality is $\tilde\beta^{\top} = \beta^{\top}(I - \Omega)^{-1}$. Let $C(z \mid \beta, \Omega)$ be equilibrium real GDP as a function of the labor productivities $z$.

**Theorem.** For every $\beta$ and $\Omega$,

$$C(z \mid \beta, \Omega) = C(z \mid \tilde\beta, 0) = \Bigl(\sum_k \tilde\beta_k\, \alpha_k\, z_k^{\sigma-1}\Bigr)^{\frac{1}{\sigma-1}}.$$

In words, input-output connections act exactly like a change in the household's taste parameters from $\beta$ to $\tilde\beta$.

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- write each industry's CES unit cost with the wage as numeraire,

    $$p_k^{1-\sigma} = \alpha_k z_k^{\sigma-1} + \sum_l \omega_{kl}\, p_l^{1-\sigma},$$

    from the dual of the CES technology, and solve it as $p^{1-\sigma} = (I - \Omega)^{-1}(\alpha\circ z^{\sigma-1})$;

- compute the household price index

    $$P_c^{1-\sigma} = \sum_k \beta_k\, p_k^{1-\sigma} = \sum_k\tilde\beta_k\alpha_k z_k^{\sigma-1};$$

- use zero profits, so that nominal income is the wage bill $w = 1$, to get $C = 1/P_c$;
- check that the economy with $(\tilde\beta, 0)$ gives the same expression. The CES unit-cost formula must be derived inline, for instance by Hölder's inequality with exponents $\sigma$ and $\sigma/(\sigma - 1)$ or by a Lagrangian.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 4, Theorem 4.1. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Page 14.
