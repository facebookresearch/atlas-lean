# HyperCube algorithm

Fix a full, self-join-free conjunctive query $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, and no repeated variables within any atom, so that each atom $S_j$ has arity $r_j = |\mathrm{vars}(S_j)| \ge 1$ and lists distinct variable indices $i_{j,1}, \dots, i_{j,r_j} \in \{1, \dots, k\}$. Fix a domain $[n]$ ($n \ge 1$), a number of servers $p \ge 1$, and positive integer **shares** $p_1, \dots, p_k \ge 1$ satisfying $\prod_{i=1}^k p_i = p$ (written $p_i = p^{e_i}$ with **share exponents** $e_i \in [0, 1]$ summing to $1$). Identify the $p$ servers with the points of the $k$-dimensional hypercube $\mathcal{P} = [p_1] \times \cdots \times [p_k]$.

The **HyperCube (HC) algorithm** with shares $(p_1, \dots, p_k)$ and load cap $L$ is the one-round randomized MPC algorithm that draws $k$ mutually independent, uniformly random hash functions $h_i \colon [n] \to [p_i]$ ($i \in \{1, \dots, k\}$) from shared randomness and executes two phases:

1. *Communication phase.* Each tuple $t = (a_1, \dots, a_{r_j})$ of relation $S_j$ is sent to every server $\mathbf{y} = (y_1, \dots, y_k)$ in its destination subcube

    $$
    \mathcal{D}_j(t) = \bigl\{\mathbf{y} \in \mathcal{P} \mid \forall m \in \{1, \dots, r_j\},\; h_{i_{j,m}}(a_m) = y_{i_{j,m}}\bigr\}.
    $$

    If the attempted routing would deliver more than $L$ bits to any server, the round fails and the execution aborts (overflowing attempted routing counts as a failed round rather than communication within the hard cap $L$).

2. *Computation phase.* Each server $\mathbf{y} \in \mathcal{P}$ locally evaluates $q$ on the sub-database of tuples it received and emits those answers; the output of the algorithm is the union of all servers' outputs.

## Depends on

- [MPC(eps) model](../mpc-model.md)
- [Query](../../conjunctive-queries/query.md)
- [Answers](../../conjunctive-queries/answers-2.md)

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §3.1, pp. 5–6](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=5).
- P. Koutris, *Query Processing for Massively Parallel Systems*, Ph.D. dissertation, University of Washington (2015), [§4.1, eq. (4.1), pp. 32–33](https://pages.cs.wisc.edu/~paris/papers/thesis.pdf#page=42).
