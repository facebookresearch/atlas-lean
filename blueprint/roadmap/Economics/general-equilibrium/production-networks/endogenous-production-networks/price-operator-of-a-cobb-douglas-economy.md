# Price operator of a Cobb–Douglas economy

In an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md), let every industry have a [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md), with exponents $\alpha_{ij}$ and productivities $A_i(S_i)$. By the [unit cost of a Cobb–Douglas technology](unit-cost-of-a-cobb-douglas-technology.md), its [price operator](fixed-points-of-the-price-operator.md) is

$$\kappa_i(P) = (1 + \mu_i) \min_{S_i \subseteq N} \frac{1}{A_i(S_i)} \prod_{j \in S_i} P_j^{\alpha_{ij}} \qquad (P \in \mathbb{R}^n_{>0}).$$

Write $\bar\sigma = \max_i \sum_{j \in N} \alpha_{ij} < 1$ and $\bar A = \max_{i, S_i} A_i(S_i)$, and let

$$c = \min\bigl\{1, \bar A^{-1/(1 - \bar\sigma)}\bigr\} > 0.$$

**Theorem.**

1. Each industry can produce with labor alone, with $\bar P_i = (1 + \mu_i)/A_i(\emptyset)$.
2. $\underline P = (c, \dots, c)$ satisfies $\kappa(\underline P) \ge \underline P$.
3. $\kappa$ is strictly subhomogeneous: $\kappa_i(tP) \ge t^{\bar\sigma} \kappa_i(P) > t\, \kappa_i(P)$ for $P \in \mathbb{R}^n_{>0}$ and $t \in (0,1)$.
4. $\kappa$ has exactly one fixed point $P^*$ in $\mathbb{R}^n_{>0}$, and $\underline P \le P^* \le \bar P$. For every network $S^*$ with $S^*_i \in \arg\min_{S_i} K_i(S_i, A_i(S_i), P^*)$ for all $i$, $\log P^*$ is given by [equilibrium prices under Cobb–Douglas technologies](equilibrium-prices-under-cobb-douglas-technologies.md) for the network $S^*$.

**Proof.**

1. $F_i(\emptyset, A_i(\emptyset), L_i, X_i) = A_i(\emptyset) L_i = 1$ for $L_i = 1/A_i(\emptyset)$, and the empty set's unit cost is $1/A_i(\emptyset)$.
2. Each term in the minimum defining $\kappa_i(\underline P)$ is $c^{\sigma_i(S_i)}/A_i(S_i)$. Since $c \le 1$ and $\sigma_i(S_i) \le \bar\sigma$, we have $c^{\sigma_i(S_i)} \ge c^{\bar\sigma}$. With $\mu_i \ge 0$, this gives $\kappa_i(\underline P) \ge c^{\bar\sigma}/\bar A$. Also $c^{1 - \bar\sigma} \le 1/\bar A$ by the choice of $c$, so $c^{\bar\sigma}/\bar A \ge c$.
3. Each term at $tP$ equals $t^{\sigma_i(S_i)}$ times the term at $P$. Since $t < 1$ and $\sigma_i(S_i) \le \bar\sigma$, we have $t^{\sigma_i(S_i)} \ge t^{\bar\sigma}$, so $\kappa_i(tP) \ge t^{\bar\sigma} \kappa_i(P)$. Finally $t^{\bar\sigma} > t$ because $\bar\sigma < 1$, and $\kappa_i(P) > 0$.
4. Existence:
    - Parts 1 and 2 are the hypotheses of [fixed points of the price operator](fixed-points-of-the-price-operator.md), so $\kappa$ has a fixed point in $[\underline P, \bar P]$.
    - By part 3 and [uniqueness of the positive fixed point of the price operator](uniqueness-of-the-positive-fixed-point-of-the-price-operator.md), it is the only positive fixed point.
    - By part 4 of the fixed-point page, $P^*_i = (1 + \mu_i) K_i(S^*_i, A_i(S^*_i), P^*)$ for every network $S^*$ of minimizers. Equilibrium prices under Cobb–Douglas technologies then identify $\log P^*$. ∎

At zero prices this operator vanishes for every industry that can use a supplier, so the lower corner of the box has to be positive. The source uses $\kappa(0)$ as the lower corner.

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)
- [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md)
- [Fixed points of the price operator](fixed-points-of-the-price-operator.md)
- [Uniqueness of the positive fixed point of the price operator](uniqueness-of-the-positive-fixed-point-of-the-price-operator.md)

## Proof depends on

- [Unit cost of a Cobb–Douglas technology](unit-cost-of-a-cobb-douglas-technology.md)
- [Fixed points of the price operator](fixed-points-of-the-price-operator.md)
- [Uniqueness of the positive fixed point of the price operator](uniqueness-of-the-positive-fixed-point-of-the-price-operator.md)
- [Equilibrium prices under Cobb–Douglas technologies](equilibrium-prices-under-cobb-douglas-technologies.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 2.4, equations (8)–(10), pp. 41–42, and Appendix A, the proofs of Theorem 1, Lemma A1 and Theorem 2, pp. 68–69.
