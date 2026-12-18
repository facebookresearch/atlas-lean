# Coding an expanding two-branch interval survivor

Let $F:I\to I$ be $C^1$ on a real interval and let $I_0,I_1$ be two disjoint compact subintervals. Assume that $F(I_i)$ contains $I_0\cup I_1$ for each $i=0,1$, and that $1<\alpha\le |F'(x)|\le\beta$ on $I_0\cup I_1$. The forward survivor $K$ is a Cantor set: a nonempty compact subset of $\mathbb R$ with no isolated points and no interval of positive length. Its binary itinerary map $h$ is a homeomorphism onto $\{0,1\}^{\mathbb N_0}$, with the product topology, and satisfies

$$
h(F(x))=\sigma(h(x)),\qquad (\sigma s)_j=s_{j+1}.
$$

## Depends on

- [Perfect sets of real numbers](../../../../Analysis/real-functions/continuity-and-functional-equations/smooth-functions-and-analytic-functions-on-perfe/is-perfect-set.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Binary itinerary on a two-branch interval survivor](two-branch-survivor-and-binary-itinerary.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [The Cantor space $\{0,1\}^{\mathbb{N}}$](../../../topological-symbolic-dynamics/orbit-equivalence-of-cantor-minimal-systems/cantor-space.md)
- [The one-sided left shift](../../../ergodic-theory/mixing/shift.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): in a fixed compact branch interval the nested nonempty closed itinerary intervals have nonempty intersection, by applying the finite-subcover property to their complements.

## Expansion

Attach the inverse-branch cylinders for finite words, their shrinking diameters giving uniqueness of the point in each intersection, and the continuity of coding and decoding from finite prefixes (§11.7, pp. 312–313; §11.4, p. 301).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=323), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.7, pp. 312–313, Theorem 11.23, symbolic conclusion after (11.58)–(11.59) and the inverse-branch proof; §11.5, p. 303, (11.29).
