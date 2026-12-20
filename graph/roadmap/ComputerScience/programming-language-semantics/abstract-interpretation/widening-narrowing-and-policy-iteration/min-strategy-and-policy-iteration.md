# Min-strategy representation and policy iteration for abstract fixed points

Policy (strategy) iteration computes fixed points of coordinate-separable piecewise-minimum monotone operators on numerical abstract domains by alternating exact evaluation of a fixed policy with greedy policy improvement.

Let $(D, \le)$ be a [complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md) of product form $D = \prod_{i=1}^m D_i$ (for example $D_i = \overline{\mathbb{R}} = \mathbb{R} \cup \{-\infty, +\infty\}$ for interval or template-bound vectors). A monotone map $F : D \to D$ admits a *coordinate-separable finite min-policy representation* if for each coordinate $i \in \{1, \dots, m\}$ there is a finite nonempty set $\Pi_i$ of local choices and monotone functions $F_{i, p} : D \to D_i$ ($p \in \Pi_i$) such that, with $\Pi = \prod_{i=1}^m \Pi_i$ and $(F_\pi(x))_i = F_{i, \pi(i)}(x)$,

$$
(F(x))_i = \min_{p \in \Pi_i} F_{i, p}(x), \qquad \text{so } F(x) = \min_{\pi \in \Pi} F_\pi(x) \quad (x \in D),
$$

and every $F_\pi : D \to D$ has a computable [least fixed point](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md) $x_\pi = \operatorname{lfp}(F_\pi)$. Because coordinate $i$ depends only on $\pi(i)$, at every $x \in D$ there exists a single policy $\pi \in \Pi$ simultaneously attaining $F_\pi(x) = F(x)$ in all coordinates.

Starting from any initial policy $\pi_0 \in \Pi$, *downward min-policy iteration* generates $(\pi_k, x_k)_{k \in \mathbb{N}}$ by:

1. **Policy evaluation:** set $x_k = \operatorname{lfp}(F_{\pi_k})$.
2. **Termination test:** if $F(x_k) = x_k$, stop and return $x_k$.
3. **Policy improvement:** choose $\pi_{k+1} \in \Pi$ such that $(F_{\pi_{k+1}}(x_k))_i = (F(x_k))_i$ for every $i$. (The page assumes the tie-breaking rule $\pi_{k+1}(i) = \pi_k(i)$ whenever $(F(x_k))_i = (x_k)_i$; Costan et al. require only $F_{\pi_{k+1}}(x_k) = F(x_k)$.)

Dually, for systems of integer equations containing multiplication with positive constants, addition, minimum and maximum, Gawlitza and Seidl's *max-strategy iteration* selects one argument of every maximum expression; each resulting conjunctive (minimum-only) system, over a lattice instrumented to record the depth of recursive descents, has at most one feasible solution, its greatest solution, computed by a generalized Bellman–Ford algorithm, and the iteration computes the least solution of the original system.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)

## Sources

- A. Costan, S. Gaubert, E. Goubault, M. Martel, and S. Putot, "A policy iteration algorithm for computing fixed points in static analysis of programs", *CAV 2005*, LNCS 3576, Springer, 2005, pp. 462–475, Sections 2–3, <https://doi.org/10.1007/11513988_46>
- T. Gawlitza and H. Seidl, "Precise fixpoint computation through strategy iteration", *ESOP 2007*, LNCS 4421, Springer, 2007, pp. 300–315, Section 3, <https://doi.org/10.1007/978-3-540-71316-6_21>
