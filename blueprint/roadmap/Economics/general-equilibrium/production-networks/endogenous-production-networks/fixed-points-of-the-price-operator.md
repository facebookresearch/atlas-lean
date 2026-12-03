# Fixed points of the price operator

Consider an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md), with its unit costs $K_i$. The *price operator* $\kappa$ maps $P \in \mathbb{R}^n_{>0}$ to

$$\kappa_i(P) = (1 + \mu_i) \min_{S_i \subseteq N} K_i\bigl(S_i, A_i(S_i), P\bigr) \qquad (i = 1, \dots, n).$$

Suppose two things.

1. Each industry can produce with labor alone: $F_i(\emptyset, A_i(\emptyset), L_i, X_i) = 1$ for some $L_i \ge 0$. Then $\bar P_i = (1 + \mu_i) K_i(\emptyset, A_i(\emptyset), P)$ is finite and does not depend on $P$, since the empty supplier set uses no goods.
2. Some $\underline P \in \mathbb{R}^n_{>0}$ satisfies $\kappa(\underline P) \ge \underline P$.

Order $\mathbb{R}^n$ componentwise.

**Theorem.**

1. $\kappa$ is nondecreasing, and $\kappa(P) \le \bar P$ for every $P \in \mathbb{R}^n_{>0}$.
2. $\underline P \le \bar P$, and $\kappa$ maps the box $B = \{P : \underline P \le P \le \bar P\}$ into itself.
3. The fixed points of $\kappa$ in $B$ form a nonempty complete lattice. In particular, $\kappa$ has a least fixed point $P^\circ \in B$: $\kappa(P^\circ) = P^\circ$, and $P^\circ \le P$ for every fixed point $P \ge \underline P$ of $\kappa$.
4. A vector $P \in \mathbb{R}^n_{>0}$ is a fixed point of $\kappa$ if and only if there are supplier sets $S_i$ with $P_i = (1 + \mu_i) K_i(S_i, A_i(S_i), P)$ and $S_i \in \arg\min_{T_i \subseteq N} K_i(T_i, A_i(T_i), P)$ for every $i$. So the price vector of every equilibrium is a fixed point of $\kappa$.

**Proof.**

1. *Monotonicity.* Let $P \le P'$ in $\mathbb{R}^n_{>0}$ and fix $S_i$. Every plan with $F_i = 1$ costs

    $$L_i + \sum_{j \in S_i} P_j X_{ij} \le L_i + \sum_{j \in S_i} P'_j X_{ij},$$

    because $X_{ij} \ge 0$. Taking the infimum gives $K_i(S_i, A_i(S_i), P) \le K_i(S_i, A_i(S_i), P')$, and a minimum over the finitely many $S_i$ keeps this inequality. *Upper bound.* The bound $\kappa_i(P) \le \bar P_i$ holds because $S_i = \emptyset$ is one of the sets in the minimum.

2. By part 1, $\underline P \le \kappa(\underline P) \le \bar P$. For $P \in B$, part 1 gives $\underline P \le \kappa(\underline P) \le \kappa(P) \le \bar P$, so $\kappa(P) \in B$.
3. The box $B$, a product of closed intervals, is a complete lattice under the componentwise order, and $\kappa : B \to B$ is monotone.
    - By [the fixed points of a monotone map form a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/fixed-points-complete-lattice.md), the fixed points of $\kappa$ in $B$ form a complete lattice.
    - By [the least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md), $\kappa$ has a least fixed point $P^\circ$ in $B$.
    - Every fixed point $P \ge \underline P$ satisfies $P = \kappa(P) \le \bar P$, so it lies in $B$, and hence $P^\circ \le P$.
4. *If.* Given such sets $S_i$, $P_i = (1 + \mu_i) K_i(S_i, A_i(S_i), P) = \kappa_i(P)$ by the choice of $S_i$. *Only if.* If $\kappa(P) = P$, take for each $i$ a set $S_i$ attaining the minimum in $\kappa_i(P)$; it exists because there are finitely many sets.

    For an equilibrium, conditions 1 (contestability) and 3 (cost minimization) of the equilibrium give exactly such sets $S^*_i$, at prices $P^* \in \mathbb{R}^n_{>0}$. ∎

Parts 1, 2 and 4 follow the source's proof of Lemma A1 and of Theorem 1, with the lower corner of the box given by hypothesis 2. Part 3 is the Knaster–Tarski theorem for the monotone map $\kappa$ on the complete lattice $B$ (Tarski, 1955, Theorem 1). For Cobb–Douglas technologies with suppliers, the unit cost at zero prices is $0$, so the lower corner has to be chosen positive: see [the price operator of a Cobb–Douglas economy](price-operator-of-a-cobb-douglas-economy.md).

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)

## Proof depends on

- [The fixed points of a monotone map form a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/fixed-points-complete-lattice.md)
- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)

## Sources

- A. Tarski, "A lattice-theoretical fixpoint theorem and its applications", *Pacific Journal of Mathematics* 5(2):285–309, 1955, <https://doi.org/10.2140/pjm.1955.5.285>: Theorem 1.
- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Appendix A, the proof of Theorem 1 and Lemma A1 with its proof (the operator $\kappa$, its monotonicity and bounds, Tarski's fixed point theorem), pp. 68–69. This page states a variant of Lemma A1, with hypothesis 2 in place of the source's lower corner.
