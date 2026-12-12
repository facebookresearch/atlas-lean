# Existence of equilibrium under labor-alone production and a sub-fixed point

Consider an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md) satisfying Assumptions 1 and 2, with its [price operator](fixed-points-of-the-price-operator.md) $\kappa$. Suppose in addition:

- (a) each industry can produce with labor alone: $F_i(\emptyset, A_i(\emptyset), L_i, X_i) = 1$ for some $L_i \ge 0$;
- (b) some $\underline P \in \mathbb{R}^n_{>0}$ satisfies $\kappa(\underline P) \ge \underline P$.

**Theorem.** The economy has an equilibrium $(P^*, S^*, C^*, L^*, X^*, Y^*)$, with $P^*$ the least fixed point of $\kappa$ that is at least $\underline P$.

Conditional version: the theorem holds under the additional hypotheses (a) and (b). The source's statement under Assumptions 1–2 alone is not established here.

**Proof.** By [fixed points of the price operator](fixed-points-of-the-price-operator.md), whose two hypotheses are (a) and (b), $\kappa$ has a least fixed point $P^*$ in the box $\underline P \le P \le \bar P$. It is positive because $\underline P$ is. By part 4 of that theorem there are supplier sets $S^*_i \in \arg\min_{T_i}K_i(T_i, A_i(T_i), P^*)$ with $P^*_i = (1 + \mu_i)K_i(S^*_i, A_i(S^*_i), P^*)$ for every $i$. By [equilibrium quantities at given prices](equilibrium-quantities-at-given-prices.md), applied to the network $S^*$, there are quantities $Y^*, C^*, X^*, L^*$ forming an equilibrium with network $S^*$ taken as given. Since each $S^*_i$ minimizes unit cost at $P^*$, no industry gains by choosing other suppliers, and the tuple is an equilibrium. ∎

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)

## Proof depends on

- [Fixed points of the price operator](fixed-points-of-the-price-operator.md)
- [Equilibrium quantities at given prices](equilibrium-quantities-at-given-prices.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 3.1, Theorem 1, p. 43, and its proof in Appendix A, pp. 68–69.
