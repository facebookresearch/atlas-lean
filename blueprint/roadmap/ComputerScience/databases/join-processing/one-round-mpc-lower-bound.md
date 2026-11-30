# One-round MPC lower bound

This node collects the one-round lower bound of Beame, Koutris and Suciu for connected, full,
self-join-free conjunctive queries in the MPC model. A conjunctive query is full when every body variable
appears in the head, self-join-free when each relation name occurs at most once, and connected when its
hypergraph is connected.

## Expansion

A sound expansion has separate pages for:

1. **Input distribution.** Matching databases: every relation of arity $r$ is a uniformly random
   $r$-dimensional matching on $[n]$.
2. **Lower bound.** Let $q$ be a connected, full, self-join-free query with fractional vertex cover
   number $\tau^*(q)$ and let $\varepsilon < 1 - 1/\tau^*(q)$. Fix the public parameters and a deterministic
   one-round MPC($\varepsilon$) protocol with separate input servers. For a worker receiving message vector $m$, let $K_m(q)$ be the
   tuples in $q(I')$ for every matching input $I'$ giving that worker $m$. Its local report must be a subset of
   $K_m(q)$. Lemma 3.8 bounds the expected size of this set for one worker; summing over the $p$ workers bounds
   the expected number of distinct answers reported by $O\bigl(\mathbb{E}[\lvert q(I) \rvert] / p^{\tau^*(q)(1-\varepsilon)-1}\bigr)$
   on a uniformly random matching database (Theorem 3.3, with $\mathbb{E}[\lvert q(I) \rvert]$ given by Lemma 3.4).
   With this local soundness on each fixed-seed protocol, the reported union $a(I)$ is a subset of $q(I)$.
   Corollary 3.5 therefore counts failure by $q(I)\setminus a(I)\ne\varnothing$ and uses Yao's principle to obtain
   its randomized failure bound on some matching input for $p=\omega(1)$. The one-round exponent lower bound
   $\varepsilon \ge 1 - 1/\tau^*(q)$ (Theorem 1.1) uses the source's load and failure-probability conventions.
3. **Matching upper bound** on matching databases by the HyperCube algorithm with share exponents
   proportional to an optimal fractional vertex cover (Proposition 3.2), as a separate page. Its
   stated failure bound depends on the matching size $n$ and server count $p$; taking one small
   constant tolerance requires a parameter regime on which that bound suffices. Failure on a
   fixed tiny input with unbounded $p$ is not the fractional-cover lower bound.

## Depends on

- [MPC(ε) communication for database queries](mpc-model.md)
- [Matching databases](matching-databases.md)
- [Query hypergraph and fractional vertex covering number](query-hypergraph-and-fractional-vertex-covering-number.md)

## Proof depends on

- [Simulating the first round with relation input servers](../../parallel-algorithms/parallel-query-communication/input-server-simulation.md) — the lower bound is derived using separate relation inputs; its application to distributed inputs requires the placement and cost-preserving simulation for the source's parameter regime.

## Sources

- Communication Steps for Parallel Query Processing (Beame, Koutris, Suciu, PODS 2013) — Beame, Koutris, Suciu; ACM PODS, author copy, Theorem 1.1, Proposition 3.2, Theorem 3.3, Lemma 3.4, Corollary 3.5 and Lemma 3.8. <https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf>
