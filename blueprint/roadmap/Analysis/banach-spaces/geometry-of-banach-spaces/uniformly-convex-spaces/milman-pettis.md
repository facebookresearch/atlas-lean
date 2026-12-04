# Uniform convexity implies reflexivity

Let $E$ be a real Banach space. Suppose it is uniformly convex: for every
$\varepsilon>0$ there is $\delta>0$ such that

$$
\|x\|,\|y\|\le 1,\quad \|x-y\|>\varepsilon
\quad\Longrightarrow\quad
\left\|\frac{x+y}{2}\right\|<1-\delta.
$$

Then the canonical evaluation map $J:E\to E^{**}$, $J(x)(f)=f(x)$, is onto.

## Proof sketch

For a norm-one bidual point, choose a unit dual functional whose value
is arbitrarily close to one. Goldstine supplies a unit-ball net converging to that
point weak-star. Eventually the midpoint of any two net points has functional
value close to one, so uniform convexity makes the net norm Cauchy. Completeness
gives a norm limit in $E$, and evaluation identifies its canonical image with
the bidual point. Scaling treats every bidual point.

## Depends on

- [Normed vector spaces](../../normed-spaces/normed-space.md)
- [Complete spaces](../../../../Topology/uniform-spaces/complete-space.md)
- [Continuous duals](../../../../Topology/topological-modules/dual-space.md)
- [Weak-star topology on a continuous dual](../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

- [Goldstine's theorem](../../duality-and-weak-topologies/goldstine.md)
- [Norm-preserving Hahn–Banach extension](../../duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [checked edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Theorem 3.31 and full proof, printed pp. 77–78.
