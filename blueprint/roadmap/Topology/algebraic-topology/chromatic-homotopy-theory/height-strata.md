# Height strata in p-typical coordinates

Fix a prime $p$ and use the universal $p$-typical coefficient ring
$A=\mathbb Z_{(p)}[v_1,v_2,\ldots]$. Put $v_0=p$. For any field-valued
point of $\operatorname{Spec}A$ and any $n\geq 1$, the resulting formal
group has height at least $n$ precisely when the point annihilates
$I_n=(p,v_1,\ldots,v_{n-1})$. It has height exactly $n$ when it also
sends $v_n$ to a nonzero element. A point of characteristic zero has
height zero, and in characteristic $p$ annihilating all of the $v_i$
gives infinite height.

Thus $\operatorname{Spec}(A/I_n)$ cuts out the height-at-least-$n$ locus,
and inverting $v_n$ on this locus selects the height-$n$ stratum.
These loci are independent of the coordinate used to measure height.

## Depends on

- [Height of a formal group law](../complex-oriented-cohomology/formal-group-height.md)
- [p-typical formal group laws](../complex-oriented-cohomology/p-typical-formal-groups.md)
- [The split p-typical Lazard coefficient map](../complex-oriented-cohomology/bordism-orientations-and-realization/formal-groups-and-orientations/p-typical-formal-groups/p-typical-lazard-retract.md)

## Proof depends on

- [Height of a formal group law](../complex-oriented-cohomology/formal-group-height.md), for invariance under coordinate change.
- [Araki polynomial generators and the formal p-series](../complex-oriented-cohomology/bordism-orientations-and-realization/formal-groups-and-orientations/p-typical-formal-groups/araki-p-series-coefficients.md), for the coefficient calculation modulo the lower height ideal.

## Sources

- Jacob Lurie, [*Heights of Formal Groups*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture12.pdf), Lecture 12, and [*The Stratification of MFG*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture13.pdf), Lecture 13.
