# Milnor exact sequence for a CW union

Let $(X,A)$ be the union of an increasing sequence of CW pairs
$(X_i,A_i)$ with $A_i=X_i\cap A$, by subcomplex inclusions. Let $\widetilde E^*$ be a reduced
generalized cohomology theory with the wedge axiom, and use
$E^q(X,A)=\widetilde E^q(X/A)$, adjoining a disjoint basepoint if $A$
is empty. For every integer $q$ there is a natural short exact sequence

$$
0\longrightarrow \lim\nolimits_i^1 E^{q-1}(X_i,A_i)
\longrightarrow E^q(X,A)
\longrightarrow \lim\nolimits_i E^q(X_i,A_i)
\longrightarrow 0.
$$

The last arrow is restriction. It is an isomorphism if the degree
$q-1$ tower is Mittag–Leffler, in particular if its transition maps
are surjective.

## Depends on

- [Reduced generalized cohomology theories](generalized-cohomology.md)
- [CW complexes](../homotopy-theory/cw-complex.md)
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md), for the comparison with the mapping telescope.
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md), for the kernel and cokernel of the difference map.
- [Mittag–Leffler towers have vanishing first derived limit](../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md), for the restriction isomorphism.

## Expansion

First compare the relative mapping telescope with the CW union, including
the case of an empty subspace. Establish the Mayer–Vietoris sequence
for the generalized theory on the even and odd cylinders. Use the wedge
axiom to identify the two adjacent Mayer–Vietoris maps, up to isomorphism,
with the difference maps on the products of the stage cohomology groups.
Their cokernel in degree $q-1$ and kernel in degree $q$ give the
short exact sequence.

## Sources

- J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974, Part III, §8, Proposition 8.1, its mapping telescope proof sketch, and the preceding discussion of inverse systems.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 3F.8, for the absolute union theorem. Apply it to the increasing union of the quotient CW complexes $X_i/A_i$.
