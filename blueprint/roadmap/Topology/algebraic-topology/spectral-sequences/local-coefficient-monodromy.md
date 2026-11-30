# Fibre monodromy and local coefficients

Let $p\colon E\to B$ be a Serre fibration, and write $F_b=p^{-1}(b)$. A path $\gamma$ from $b_0$ to $b_1$ determines an isomorphism $H_q(F_{b_0};R)\to H_q(F_{b_1};R)$. One way to describe it is to pull the fibration back along $\gamma\colon[0,1]\to B$. The inclusions of the two endpoint fibres into this pullback are weak homotopy equivalences and hence induce isomorphisms on singular homology. Transport is the first inclusion on homology followed by the inverse of the second.

Transport depends on the homotopy class of the path relative to its endpoints, and concatenation composes the transports. Hence $b\mapsto H_q(F_b;R)$ is a local system $\mathcal H_q(F;R)$ on the fundamental groupoid of $B$. At a basepoint, loops act on the fibre homology; this is the *monodromy action*. When $B$ is simply connected, this local system is isomorphic to the constant system with value the homology of a chosen fibre. A connected base alone does not make the action trivial.

Cohomology is contravariant. A covariant cohomology local system assigns to $\gamma$ the cohomology map induced by transport along the reversed path. This convention keeps the assignment compatible with concatenation and with the cup product on the fibres.

## Depends on

- [Serre fibrations](../homotopy-and-cw-complexes/serre-fibration.md)
- [Local coefficients](../homology-and-cohomology/local-coefficients.md): a local system specifies how the group at one vertex is compared with the group at another.
- [Singular homology](../singular-homology/README.md): the induced maps on ordinary fibre homology supply the transport isomorphisms.

## Proof depends on

- [Weak homotopy equivalences induce singular homology isomorphisms](../singular-homology/weak-equivalence-homology-isomorphism.md): the two inclusions of endpoint fibres into the pullback over an interval give invertible maps on homology.

## Sources

- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, “Local Coefficients,” for the fibre homology system.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.007), second edition, “The Leray–Serre spectral sequence I.”
