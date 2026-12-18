# Harnack’s convergence principle for increasing harmonic functions

Let $U\subseteq\mathbb C$ be a nonempty connected open set and let $u_1\le u_2\le\cdots$ be real harmonic functions on $U$. Exactly one of the following occurs:

- On every compact $K\subset U$ the sequence tends uniformly to $+\infty$: for every real $M$, eventually $u_j(z)>M$ for every $z\in K$.
- The sequence converges uniformly on every compact subset of $U$ to a real-valued harmonic function on $U$.

The terms need not themselves be nonnegative.

## Depends on

- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Compact space](../../../../Topology/topological-spaces/neighbourhood-filters-and-limits/compact-space.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Linear combinations of harmonic functions are harmonic](../../harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md): subtract the first term, or take $u_m-u_j$ with $m\ge j$, to obtain nonnegative harmonic functions.
- [Harnack's inequality for harmonic functions](../harnack-inequality.md): enclose the compact set and comparison point in a relatively compact connected open neighborhood; the same constant compares values of each nonnegative term or difference.
- [A compact-uniform limit of planar harmonic functions is harmonic](locally-uniform-harmonic-limits.md): in the finite case the compact-uniform Cauchy estimates give a harmonic limit.

## Expansion

Attach the enclosure of a compact set and a comparison point in a relatively compact connected open subset of the domain, as in the proof of Corollary 7.2.8, pp. 180–181.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.2.4, Theorem 7.2.9 and proof, pp. 182–183; compact comparison in Corollary 7.2.8, pp. 180–181.
