# Fibre monodromy and local coefficients

Let $p\colon E\to B$ be a Serre fibration, and write $F_b=p^{-1}(b)$. A path $\gamma$ from $b_0$ to $b_1$ determines an isomorphism $H_q(F_{b_0};R)\to H_q(F_{b_1};R)$. One way to describe it is to pull the fibration back along $\gamma\colon[0,1]\to B$. The inclusions of the two endpoint fibres into this pullback are weak homotopy equivalences and hence induce isomorphisms on singular homology. Transport is the first inclusion on homology followed by the inverse of the second.

Transport depends on the homotopy class of the path relative to its endpoints, and concatenation composes the transports. Hence $b\mapsto H_q(F_b;R)$ is a local system $\mathcal H_q(F;R)$ on the fundamental groupoid of $B$. At a basepoint, loops act on the fibre homology; this is the *monodromy action*. When $B$ is simply connected, this local system is isomorphic to the constant system with value the homology of a chosen fibre. A connected base alone does not make the action trivial.

Cohomology is contravariant. A covariant cohomology local system assigns to $\gamma$ the cohomology map induced by transport along the reversed path. This convention keeps the assignment compatible with concatenation and with the cup product on the fibres.

## Depends on

- [Serre fibrations](../homotopy-theory/serre-fibration.md)
- [Local coefficients](../homology-cohomology/local-coefficients.md): a local system specifies how the group at one vertex is compared with the group at another.
- [Singular homology with coefficients](../homology-cohomology/singular-homology-functor.md): maps on ordinary fibre homology supply the covariant transports.
- [Singular cohomology with coefficients](../homology-cohomology/singular-cohomology-coefficients.md): pullbacks on fibre cohomology instead use the reversed path.

## Proof depends on

- [Weak homotopy equivalences induce singular homology isomorphisms](../homology-cohomology/singular-homology/weak-equivalence-homology-isomorphism.md): apply this to the two endpoint fibres of the fibration pulled back along a path.
- [The long exact homotopy sequence of a pair](../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md): disk lifting identifies the relative homotopy groups of the total space and fibre over an interval with the homotopy groups of the interval.

## Expansion

Use pullbacks of the fibration over the interval and square to show
that endpoint inclusion is a weak equivalence and that a homotopy
relative to the endpoints gives the same transport. Naturality with
respect to subdivision of an interval gives the composition law.
Include the comparison for ordinary cohomology, with reversed transport.

## Sources

- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, “Local Coefficients,” for the fibre homology system.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §4.2, Theorem 4.41, for the homotopy groups of a fibration and its fibre.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.007), second edition, “The Leray–Serre spectral sequence I.”
