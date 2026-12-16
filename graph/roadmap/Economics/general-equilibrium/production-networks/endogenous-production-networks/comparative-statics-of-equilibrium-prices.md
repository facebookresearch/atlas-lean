# Comparative statics of equilibrium prices

Consider two [economies with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md) that differ only in their technology shifters and distortions:

- productivities $A$ and $A'$ with $A'_i(S_i) \ge A_i(S_i)$ componentwise for every $i$ and $S_i$;
- distortions $\mu$ and $\mu'$ with $\mu'_i \le \mu_i$ for every $i$.

Let $\kappa$ and $\kappa'$ be their [price operators](fixed-points-of-the-price-operator.md), and suppose $\kappa'$ is [strictly subhomogeneous](uniqueness-of-the-positive-fixed-point-of-the-price-operator.md).

**Theorem.** If $P^*$ is an equilibrium price vector of the first economy and $P^{**}$ one of the second, then $P^{**} \le P^*$.

**Proof.**

1. *$\kappa' \le \kappa$ on $\mathbb{R}^n_{>0}$.* Fix $i$, $S_i$ and $P \in \mathbb{R}^n_{>0}$, and take a plan $(L_i, X_i)$ with $F_i(S_i, A_i(S_i), L_i, X_i) = 1$.
    - Since $F_i$ is increasing in its technology argument, $c = F_i(S_i, A'_i(S_i), L_i, X_i) \ge 1$.
    - By constant returns to scale, the plan $(L_i, X_i)/c$ produces $1$ with technology $A'_i(S_i)$, and costs at most what $(L_i, X_i)$ costs.
    - Hence $K_i(S_i, A'_i(S_i), P) \le K_i(S_i, A_i(S_i), P)$.

    Multiplying by $1 + \mu'_i \le 1 + \mu_i$ and taking the minimum over $S_i$ gives $\kappa'_i(P) \le \kappa_i(P)$.

2. By part 4 of [fixed points of the price operator](fixed-points-of-the-price-operator.md), $P^*$ and $P^{**}$ are positive fixed points of $\kappa$ and $\kappa'$.
3. Let $\nu = \min_i P^*_i / P^{**}_i$, attained at $r$, and suppose $\nu < 1$. Since $\nu P^{**} \le P^*$ and $\kappa'$ is nondecreasing,

    $$P^*_r = \kappa_r(P^*) \ge \kappa'_r(P^*) \ge \kappa'_r(\nu P^{**}) > \nu\, \kappa'_r(P^{**}) = \nu P^{**}_r = P^*_r,$$

    a contradiction. Hence $\nu \ge 1$, that is, $P^{**} \le P^*$. ∎

Strict subhomogeneity holds, for instance, under the hypotheses of part 2 of [uniqueness of the positive fixed point](uniqueness-of-the-positive-fixed-point-of-the-price-operator.md). The source compares the two price vectors by iterating $\kappa'$ from $P^*$ and using the uniqueness of equilibrium prices.

The page assumes that $\kappa'$ is strictly subhomogeneous. The source's Theorem 4 assumes only its Assumptions 1 and 2.

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)
- [Fixed points of the price operator](fixed-points-of-the-price-operator.md)
- [Uniqueness of the positive fixed point of the price operator](uniqueness-of-the-positive-fixed-point-of-the-price-operator.md)

## Proof depends on

- [Fixed points of the price operator](fixed-points-of-the-price-operator.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 4.1, Theorem 4, p. 45, and its proof in Appendix A, pp. 72–73.
