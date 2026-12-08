# Detailed balance and complex balance under formal balancing

Let $V$ and $S$ be finite sets of vertices and species, let $y : V \to \mathbb{N}^S$ label the vertices by complexes, not necessarily distinct, and let $\kappa$ be the rate matrix of a [reversible mass-action system](is-reversible-rates.md): $\kappa_{ii} = 0$, $\kappa_{ij} \ge 0$, and $\kappa_{ij} > 0$ implies $\kappa_{ji} > 0$. Then the rate constants are [formally balanced](is-formally-balanced.md) and the system is [complex balanced](is-complex-balanced.md) if and only if the system is [detailed balanced](is-detailed-balanced.md). Here, with the [monomials](monomial.md) $c^{y_i} = \prod_s c_s^{y_{i,s}}$:

- *formally balanced*: for every cycle $v_0, \dots, v_{m+2}$ of at least $3$ distinct vertices with $\kappa_{v_i v_{i+1}} > 0$ for every $i$ (indices modulo the length), the product of the rate constants along the cycle equals the product along the reversed cycle;
- *complex balanced*: some positive $c \in \mathbb{R}^S$ has $\sum_j \kappa_{ji} c^{y_j} = \big(\sum_j \kappa_{ij}\big) c^{y_i}$ at every vertex $i$;
- *detailed balanced*: some positive $c$ has $\kappa_{ij} c^{y_i} = \kappa_{ji} c^{y_j}$ for all vertices $i$, $j$.

## Remarks

Dickenstein and Pérez Millán (Theorem 1.1) write, for a reversible network with complex matrix $Y$, $CB_Y \cap FB_Y = DB_Y$: under formal balancing, the Wegscheider (Feinberg circuit) conditions on the rate constants, a reversible system is detailed balanced if and only if it is complex balanced. Their reaction graph labels its vertices by the rows of the complex matrix $Y$, which they do not require to be distinct, and complex balance is $\Psi(c)A_\kappa = 0$ (Definition 1.1), balance at every vertex, as here. When the labels are distinct, so that vertices are complexes, this is the complex balance of [complex-balanced concentrations](../../complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md), balance at every complex, for the network whose reactions are the edges with their rates; when a complex labels two vertices, balance at every vertex can be strictly stronger. The theorem generalizes the cases where the reaction graph has no cycles and where the network has deficiency zero.

## Sources

- A. Dickenstein and M. Pérez Millán, How far is complex balancing from detailed balancing?, Bull. Math. Biol. 73 (2011), 811–828, Theorem 1.1. <https://arxiv.org/abs/1001.0947>
