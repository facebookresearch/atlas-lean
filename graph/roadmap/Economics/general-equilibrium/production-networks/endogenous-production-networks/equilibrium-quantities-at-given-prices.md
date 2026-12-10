# Equilibrium quantities at given prices

In an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md) satisfying Assumptions 1 and 2, fix a network $S = (S_1, \dots, S_n)$.

**Theorem.** A price vector $P^* \in \mathbb{R}^n_{>0}$ is the price vector of an equilibrium with network $S$ in which each $S_i$ is taken as given if and only if

$$P^*_i = (1 + \mu_i) K_i\bigl(S_i, A_i(S_i), P^*\bigr) \quad \text{for every } i.$$

In that case the equilibrium quantities $Y^*$, $C^*$, $X^*$ and $L^*$ are uniquely determined by $P^*$.

The "only if" direction is the contestability condition of the equilibrium. The source proves the "if" direction by writing nominal outputs as the fixed point of a map built from the household's demand and the unit input requirements, and showing that this map is a contraction.

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)

## Proof depends on

None.

## Proof sketch

Assumptions 1 and 2 suffice. A proof must write out:

- the unit input requirements $x^*_{ij}$ and $l^*_i$ of the cost-minimizing plans at $P^*$. They exist because all prices are positive and the feasible set is closed, they are unique by strict quasi-concavity, they are independent of output by constant returns, and $l^*_i > 0$ because labor is essential;
- the fixed-point equation for net nominal outputs $Z_j = \bigl(1 - (1 - \lambda_j)\frac{\mu_j}{1+\mu_j}\bigr)P^*_jY_j$, namely $Z = \hat C(I(Z)) + \mathcal X^{\top}D^{-1}Z$. Here $\mathcal X_{ij} = P^*_jx^*_{ij}/P^*_i$, $D$ is the diagonal matrix of the factors

    $$1 - (1-\lambda_j)\frac{\mu_j}{1+\mu_j} = \frac{1 + \lambda_j\mu_j}{1 + \mu_j},$$

    and household income is $I(Z) = 1 + \sum_j\frac{\lambda_j\mu_j}{1 + \lambda_j\mu_j}Z_j$;

- the contraction in the $\ell^1$ norm, which needs no differentiability of demand:
    - since $u$ is increasing, the budget binds, and since all goods are normal, nominal demands move together with income. So

        $$\sum_i|\hat C_i(I) - \hat C_i(I')| = |I - I'| \le \sum_j\frac{\lambda_j\mu_j}{1+\lambda_j\mu_j}|Z_j - Z'_j|;$$

    - the input part has column sums $\frac{1+\mu_j}{1+\lambda_j\mu_j}\sum_i P^*_ix^*_{ji}/P^*_j$, and $\sum_iP^*_ix^*_{ji} < K_j = P^*_j/(1+\mu_j)$ because $l^*_j > 0$ at the wage $W = 1$;
    - the two column sums add to less than $\frac{\lambda_j\mu_j + 1}{1 + \lambda_j\mu_j} = 1$, a bound that does not depend on $Z$;
- the recovery of all quantities from the unique fixed point, and labor-market clearing from the household's budget (Walras' law).

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 3.1, Lemma 1, pp. 42–43, and its proof in Appendix A, equations (A1)–(A4), pp. 67–68.
