# Relocating the pole of a Cauchy kernel

Let $K\subset\mathbb C$ be compact, $p\in\mathbb C\setminus K$, and let $q$ lie in the same component of $\widehat{\mathbb C}\setminus K$ as $p$. For each $\varepsilon>0$ one can approximate $1/(z-p)$ uniformly on $K$ within $\varepsilon$ by a rational function with its only allowed pole at $q$. When $q=\infty$ the approximants are polynomials.

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Chordal distance on the Riemann sphere](../../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md): the spherical topology on $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$.
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md): a component is a maximal connected subset.
- [Subspace topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the complement has the subspace topology of the sphere.
- [Uniform rational approximation with prescribed pole locations](uniform-approximation-with-prescribed-poles.md)

## Proof depends on

- [Tail of a geometric series](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): for a single step, expand in $(p-q)/(z-q)$ and retain finitely many powers. To move the pole to infinity use a distant finite pole and instead expand in $z/q_1$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): in each step the ratio has a common modulus bound strictly below one on the compact set, so truncation works uniformly.
- [Chain of discs along a path avoiding a compact set](chain-of-discs-along-a-path-avoiding-a-compact-set.md): the finite chain from $p$ to $q$ keeping a fixed distance from $K$, allowing successive single-step moves.
- [Powers of a uniformly approximated function](../../../../../Topology/function-spaces/uniform-approximation-and-function-algebras/powers-of-a-uniformly-approximated-function.md)
- [Linear combinations of uniformly approximated functions](../../../../../Topology/function-spaces/uniform-approximation-and-function-algebras/linear-combinations-of-uniformly-approximated-functions.md)
- [Transitivity of uniform approximation](../../../../../Topology/function-spaces/uniform-approximation-and-function-algebras/transitivity-of-uniform-approximation.md): these three propagate approximants along the chain.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=211), version 1.10 (November 5, 2026), §9.2, Lemma 9.2.2, pp. 211–212; the algebra-of-approximants facts it uses are posed as an exercise in Exercise 9.2.1(a–c), p. 211.
