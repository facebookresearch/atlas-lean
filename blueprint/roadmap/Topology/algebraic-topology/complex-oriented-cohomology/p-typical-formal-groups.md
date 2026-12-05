# p-typical formal group laws

Fix a prime $p$ and a commutative $\mathbb Z_{(p)}$-algebra $R$. A
one-dimensional commutative formal group law $F/R$ is **$p$-typical** if
its root average $f_q(x)$ vanishes for every prime $q\ne p$.

Equivalently, in $R[\zeta_q][[x]]$ this is the condition

$$
x+_F\zeta_qx+_F\cdots+_F\zeta_q^{q-1}x=0
\qquad(q\ne p\text{ prime}).
$$

The root average applies the compositional inverse $[1/q]_F$ to this
sum, so it has the same vanishing condition. The definition applies to
rings with $p$-torsion. The logarithm criterion, Cartier coordinate, and
universal coefficient ring are developed separately in the
[p-typical formal group constructions](bordism-orientations-and-realization/formal-groups-and-orientations/p-typical-formal-groups/README.md).

## Depends on

- [Commutativity of a formal group law](../../../RingTheory/formal-power-series/commutative-formal-group-law.md)
- [The root-of-unity average of a formal group](bordism-orientations-and-realization/formal-groups-and-orientations/p-typical-formal-groups/formal-group-root-of-unity-average.md)

## Proof depends on

- [Integral descent and order of a root average](bordism-orientations-and-realization/formal-groups-and-orientations/p-typical-formal-groups/formal-group-root-average-descent.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Definition A2.1.22, p. 348, with A2.1.20–21, p. 347.
