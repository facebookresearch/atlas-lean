# Critical pieces are saturated before direction specialization

Fix a prime component of a level of the canonical Whitney filtration of a pole hypersurface over a field $K\subseteq\mathbb C$. Let $C\subseteq K[z_1,\ldots,z_d,y]$ be the finite collection consisting of generators for that component and the logarithmic minors that define its critical points in the direction variables $y$. Homogenize the elements of $C$ in the spatial variables $z$ only, with homogenizing variable $Z_0$, and let $C^{\mathrm h}$ be the ideal they generate in $K[Z_0,\ldots,Z_d,y]$. Set

$$
b=Z_0Z_1\cdots Z_d,
\qquad
D=C^{\mathrm h}:\langle b\rangle^\infty.
$$

Then $V(D)$ is the algebraic closure of $V(C^{\mathrm h})\setminus V(b)$, with the direction coordinates $y$ left as variables. For a fixed direction $r$, the boundary system is formed after this saturation by substituting $y=r$ in $D$ and adjoining $b$ to its generators. Algorithm 1 applies this construction to each prime component visited in its loop over the filtration levels.

## Depends on

- [Ideal saturation](ideal-saturation.md)
- [Constructible systems for stratified critical points](constructible-systems-for-stratified-critical-points.md)
- [Critical point at infinity in a fixed direction](critical-point-at-infinity.md)
- [Projective space](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/b-zout-s-theorem/proj-space.md)

## Proof depends on

- [The zero set of an ideal saturation is the algebraic closure of the difference](zero-set-of-an-ideal-saturation.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §8.2.2, critical equations from a prime filtration component and the logarithmic-minor matrix (8.3), printed pp. 244–245; §8.2.3, spatial homogenization, saturation with direction variables left free, and specialization after saturation, printed pp. 249–250; Algorithm 1, printed pp. 250–251. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
