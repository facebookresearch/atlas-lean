# Harmonic functions with the same derivatives at a point of a connected open set coincide

Let $n \ge 1$, let $\Omega \subseteq \mathbb{R}^n$ be a connected open set and let $u, v \in C^2(\Omega)$ be
harmonic on $\Omega$. Suppose there is a point $\bar x \in \Omega$ with
$\partial^\alpha u(\bar x) = \partial^\alpha v(\bar x)$ for every multi-index $\alpha \in \mathbb{N}_0^n$ (the
case $\alpha = 0$ included). Then $u = v$ on $\Omega$.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Harmonic functions are smooth](harmonic-functions-are-smooth.md): the partial derivatives of every order exist.
- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md): the coordinate derivatives iterated in $\partial^\alpha$.
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md): the open domain with its subspace topology.

## Proof depends on

- [Harmonic functions are real-analytic](harmonic-functions-are-real-analytic.md): the set of points where all derivatives agree is open.
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): the common zero set of the differences of the derivatives is relatively closed.

## Related topics

- [A harmonic function vanishing on a set of positive measure is zero](../uniqueness-and-growth-of-harmonic-functions/eq-zero-of-harmonic-on-nhd-of-vanishing.md): another form of unique continuation, in the plane.

## Sources

- J. K. Hunter, *Notes on Partial Differential Equations*, lecture notes, University of California, Davis (revised 2014), Corollary 2.11, §2.2, p. 25, [author's copy](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf).
