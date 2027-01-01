# One-point tests for convergence of nonnegative harmonic functions

Let $U\subseteq\mathbb C$ be a domain, let $p\in U$, and let $u_n:U\to[0,\infty)$ be harmonic. No monotonicity in $n$ is assumed.

- If $u_n(p)\to+\infty$, then $u_n\to+\infty$ uniformly on every compact subset of $U$: for each compact $K\subset U$ and each real $M$, eventually $u_n(z)>M$ for every $z\in K$.
- If a harmonic function $h:U\to\mathbb R$ satisfies $u_n\le h$ on $U$ for every $n$, and $u_n(p)\to h(p)$, then $u_n\to h$ uniformly on every compact subset of $U$.

In the second assertion the values at $p$ must approach the value of the given harmonic upper bound, not just an arbitrary finite limit.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonicity refers to the real Laplacian in the plane.
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md): the open set is connected, so the value at the chosen point can control compact sets throughout the domain.
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md): the convergence is uniform separately on each compact set.
- [Extended supremum norm on a set](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): for the finite limit the supremum of the absolute difference on the compact set tends to zero.

## Proof depends on

- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md): enclose $K\cup\{p\}$ in a connected open set $V$ with compact closure in $U$. Indeed, the points reachable from $p$ by a finite chain of intersecting open discs with closures in $U$ form an open and relatively closed nonempty subset of $U$. Cover the compact set by finitely many such discs and include their finite connecting chains; the resulting union serves as $V$.
- [Harnack's inequality for harmonic functions](../maximum-principle-for-harmonic-functions/harnack-inequality.md): on this $V$ there is a single $C>0$ comparing any two values of every nonnegative harmonic function on $U$. Thus $u_n(z)\ge u_n(p)/C$ for every $z\in K$, proving the assertion at infinity.
- [Linear combinations of harmonic functions are harmonic](../harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md): $h-u_n$ is harmonic and nonnegative. Apply the same comparison in the opposite direction: $0\le h(z)-u_n(z)\le C(h(p)-u_n(p))$ for all $z\in K$. The right side tends to zero.

## Related topics

- [Compactness of sequences of harmonic functions bounded in $L^1$ on compact sets](compactness-of-locally-integrable-bounded-harmonic-sequences.md): a bound on local integrals yields a convergent subsequence, whereas these one-point tests control the whole sequence.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=183), v1.10 (November 5, 2026), §7.2.4. Compact Harnack comparison is Corollary 7.2.8, pp. 180–181. The comparison proving propagation of divergence appears in the proof of Theorem 7.2.9 on [p. 182](https://www.jirka.org/ca/ca.pdf#page=182); it uses only nonnegativity and divergence at the chosen point. Convergence to a harmonic upper bound is stated in the prose on p. 183. The two one-point tests without monotonicity are posed as an exercise in Exercise 7.2.25(a–b), p. 183.
