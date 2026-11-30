# Milnor exact sequence for a CW union

Let $(X,A)$ be the union of an increasing sequence of CW pairs
$(X_i,A_i)$ by subcomplex inclusions, and let $E^*$ be a generalized
cohomology theory satisfying the wedge axiom. For each integer $q$
there is a natural short exact sequence

$$
0\longrightarrow \lim\nolimits_i^1 E^{q-1}(X_i,A_i)
\longrightarrow E^q(X,A)
\longrightarrow \lim\nolimits_i E^q(X_i,A_i)
\longrightarrow 0 .
$$

The last arrow is restriction. The derived limit vanishes when the
degree $q-1$ tower has surjective transition maps. In that case the
finite stages determine $E^q(X,A)$ without a derived-limit term.

## Depends on

- [Reduced generalized cohomology theories](generalized-cohomology.md)
- [CW complexes](../homotopy-and-cw-complexes/cw-complex.md)

## Sources

- [J. F. Adams, *Stable Homotopy and Generalised Homology*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-latex2.pdf), University of Chicago Press, 1974, Part III, §8, Proposition 8.1 and the preceding description of the Mittag–Leffler condition.
