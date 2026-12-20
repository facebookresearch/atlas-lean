# One-round MPC upper bound on matching databases by the HyperCube algorithm

Let $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ be a connected, full, self-join-free conjunctive query with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, and no repeated variables within any atom, so that each atom $S_j$ has arity $r_j = |\mathrm{vars}(S_j)| \ge 1$, with total arity $r = \sum_{j=1}^\ell r_j$. Fix a fractional vertex cover $\mathbf{v} = (v_1, \dots, v_k)$ of $q$ with total weight $\tau = \sum_{i=1}^k v_i \ge 1$, and set $\varepsilon = 1 - 1/\tau \in [0, 1)$. Fix integers $n \ge 2$ and $p \ge 1$ such that the shares $p_i = p^{v_i / \tau}$ ($i \in \{1, \dots, k\}$) are positive integers (so $\prod_{i=1}^k p_i = p$). On every matching database $I = (S_1, \dots, S_\ell)$ over $[n]$ (with tuple-encoding input size $M = r n \lceil \log_2 n \rceil$ bits), the one-round HyperCube algorithm with share exponents $e_i = v_i / \tau$ satisfies:

1. Whenever the attempted routing stays within the load cap $L$ at every server (if any server would receive more than $L$ bits, the round fails and the execution aborts rather than communicating within the hard cap), the union of the servers' local outputs equals $q(I)$ exactly (every answer tuple $\mathbf{a} = (a_1, \dots, a_k) \in q(I)$ is emitted by server $(h_1(a_1), \dots, h_k(a_k))$, and no false tuple is emitted).
2. For every server $\mathbf{y} \in \mathcal{P}$ and every relation $S_j$, the number of tuples of $S_j$ routed to $\mathbf{y}$ is a sum of $n$ mutually independent Bernoulli random variables, each with success probability $1 / \prod_{i : x_i \in \mathrm{vars}(S_j)} p_i$, and therefore has expectation $n / \prod_{i : x_i \in \mathrm{vars}(S_j)} p_i \le n / p^{1-\varepsilon}$.
3. For every $\delta > 0$, with per-server load cap $L = (1 + \delta)\, M / p^{1-\varepsilon}$ bits, the probability that the attempted routing would deliver at least $(1 + \delta)\, n / p^{1-\varepsilon}$ tuples from some relation $S_j$ to some server (and hence the probability that some server would exceed load $L$ and the round fails) is at most

    $$
    \eta \le \ell\, p\, \exp\!\left(-\frac{\delta^2}{2 + \delta} \cdot \frac{n}{p^{1-\varepsilon}}\right).
    $$

In particular, choosing an optimal fractional vertex cover ($\tau = \tau^*(q)$) computes $q$ on matching databases in one round in $\mathrm{MPC}(\varepsilon)$ with space exponent $\varepsilon = 1 - 1/\tau^*(q)$ and failure probability at most $\ell\, p\, \exp\bigl(-\frac{\delta^2}{2 + \delta} \cdot \frac{n}{p^{1-\varepsilon}}\bigr)$ (which is $\exp(-\Omega(n / p^{1-\varepsilon}))$ when $n / p^{1-\varepsilon} = \omega(\log p)$). When every atom has arity $r_j \ge 2$ (no unary relations), this space exponent matches the [one-round randomized lower bound](one-round-mpc-randomized-lower-bound.md) for sound one-round input-server $\mathrm{MPC}(\varepsilon)$ algorithms ($A(I) \subseteq q(I)$) in the regime where $p = \omega(1)$, the required failure probability is $o(n^{\chi(q)})$, and $n$ and $p$ satisfy $\ell\, p\, \exp\bigl(-\frac{\delta^2}{2 + \delta} \cdot \frac{n}{p^{1-\varepsilon}}\bigr) = o(n^{\chi(q)})$ (for instance, $n / p^{1-\varepsilon} = \omega(\log p + |\chi(q)| \log n)$).

## Depends on

- [HyperCube algorithm](hypercube-algorithm.md)
- [MPC(eps) model](../mpc-model.md)
- [Matching databases](../matching-databases.md)
- [Is Fractional Vertex Cover](../is-fractional-vertex-cover.md)
- [Query hypergraph and fractional vertex covering number](../query-hypergraph-and-fractional-vertex-covering-number.md)
- [Query characteristic](query-characteristic.md)

## Proof depends on

- [Matching condition on a relation](../is-matching.md)
- [Size of a matching relation](../card-eq.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)
- [One-round MPC lower bound for randomized algorithms](one-round-mpc-randomized-lower-bound.md)

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §1, Theorem 1.1, p. 2, and §3.1, Proposition 3.2 and proof, pp. 5–6](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=6).
- P. Koutris, *Query Processing for Massively Parallel Systems*, Ph.D. dissertation, University of Washington (2015), [§4.1, pp. 32–35](https://pages.cs.wisc.edu/~paris/papers/thesis.pdf#page=42).
