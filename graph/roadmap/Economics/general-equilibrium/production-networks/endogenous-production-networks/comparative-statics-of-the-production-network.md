# Comparative statics of the production network

Consider an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md) whose unit costs are quasi-submodular in the sense of part 2 of a [positive technology shock](positive-technology-shock.md): for every industry $i$ and every price vector $P$, the function $k^P_i(S, B) = K_i(S, B(S), P)$ is quasi-submodular on the lattice $2^N \times \mathcal A_i$.

For technologies $A$ and prices $P$, let $\mathcal M_i(A, P) = \arg\min_{S \subseteq N} K_i(S, A_i(S), P)$ be industry $i$'s set of cost-minimizing supplier sets.

Compare this economy with technologies $A$ and distortions $\mu$ to the same economy with technologies $A'$ and distortions $\mu'$. Suppose that:

- $A \to A'$ is a positive technology shock, or $A' = A$;
- $\mu' \le \mu$;
- the unit costs with technologies $A'$ satisfy the [technology-price single-crossing condition](technology-price-single-crossing-condition.md);
- the price operator of the second economy is [strictly subhomogeneous](uniqueness-of-the-positive-fixed-point-of-the-price-operator.md).

**Theorem.**

1. Each $\mathcal M_i(A, P)$ is closed under unions, so it has a largest element $\bar S_i(A, P)$.
2. If $P^*$ and $P^{**}$ are equilibrium price vectors of the first and second economy, then

    $$\bar S_i(A, P^*) \subseteq \bar S_i(A', P^{**}) \quad \text{for every } i.$$

    In particular, if each industry has a unique cost-minimizing supplier set at both equilibria, the equilibrium network weakly expands: $S^*_i \subseteq S^{**}_i$.

**Proof.**

1. Fix $i$, $A$ and $P$, and let $S, T \in \mathcal M_i(A, P)$. In the lattice, let $x = (S, A_i)$ and $y = (T, A_i)$, so that $x \wedge y = (S \cap T, A_i)$ and $x \vee y = (S \cup T, A_i)$. Since $S$ is a minimizer, $k^P_i(x) \le k^P_i(x \wedge y)$. Quasi-submodularity gives $k^P_i(x \vee y) \le k^P_i(y)$, which is the minimum, so $S \cup T \in \mathcal M_i(A, P)$. A nonempty finite family closed under unions has a largest element, the union of its members.
2. *Step 1: the technology change at the old prices.* Let $S = \bar S_i(A, P^*)$ and $T = \bar S_i(A', P^*)$. Let $x = (S, A_i)$ and $y = (T, A'_i)$; since $A_i \le A'_i$, $x \wedge y = (S \cap T, A_i)$ and $x \vee y = (S \cup T, A'_i)$. Since $S$ minimizes at technology $A$, $k^{P^*}_i(x) \le k^{P^*}_i(x \wedge y)$. Quasi-submodularity gives

    $$K_i(S \cup T, A'_i(S \cup T), P^*) \le K_i(T, A'_i(T), P^*),$$

    so $S \cup T \in \mathcal M_i(A', P^*)$. Hence $S \cup T \subseteq T$, that is, $\bar S_i(A, P^*) \subseteq \bar S_i(A', P^*)$.

    *Step 2: the price change at the new technology.* By [comparative statics of equilibrium prices](comparative-statics-of-equilibrium-prices.md), $P^{**} \le P^*$. Let $S = \bar S_i(A', P^*)$ and $T = \bar S_i(A', P^{**})$.

    - As in part 1, with $x = (S, A'_i)$ and $y = (T, A'_i)$ at prices $P^*$: $S$ is a minimizer, so quasi-submodularity gives $K_i(S \cup T, A'_i(S \cup T), P^*) \le K_i(T, A'_i(T), P^*)$.
    - Since $T \subseteq S \cup T$ and $P^{**}_j \le P^*_j$ for every $j \ne i$, the single-crossing condition gives $K_i(S \cup T, A'_i(S \cup T), P^{**}) \le K_i(T, A'_i(T), P^{**})$.
    - So $S \cup T \in \mathcal M_i(A', P^{**})$, hence $S \cup T \subseteq T$ and $\bar S_i(A', P^*) \subseteq \bar S_i(A', P^{**})$.

    Combining the two steps proves the inclusion. If each $\mathcal M_i$ has a single element at both equilibria, then $S^*_i = \bar S_i(A, P^*)$ and $S^{**}_i = \bar S_i(A', P^{**})$ by part 4 of [fixed points of the price operator](fixed-points-of-the-price-operator.md). ∎

This is a restricted reading of the source's theorem in two ways:

- it compares the largest cost-minimizing supplier sets, which coincide with the equilibrium networks when the minimizers are unique;
- it assumes the quasi-submodularity of unit costs and the strict subhomogeneity of the price operator also when only distortions fall. The source states that case under the single-crossing condition alone.

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)
- [Technology-price single-crossing condition](technology-price-single-crossing-condition.md)
- [Positive technology shock](positive-technology-shock.md)
- [Uniqueness of the positive fixed point of the price operator](uniqueness-of-the-positive-fixed-point-of-the-price-operator.md)

## Proof depends on

- [Comparative statics of equilibrium prices](comparative-statics-of-equilibrium-prices.md)
- [Fixed points of the price operator](fixed-points-of-the-price-operator.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 4.2, Theorem 5, p. 47, and its proof in Appendix A, p. 73.
