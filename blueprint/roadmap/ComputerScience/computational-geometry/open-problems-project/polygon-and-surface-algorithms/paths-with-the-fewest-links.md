# Paths with the fewest links

**Question as posed (TOPP 22).** Given a polygonal domain with $n$ vertices (polygonal obstacles) and two points $s,t$ in it, a minimum-link path is a path from $s$ to $t$ inside the domain made of the fewest straight segments. Can one be computed in $o(n^2)$ time? A companion question: how hard is the same problem among polyhedral obstacles in $\mathbb{R}^3$?

**Published results.** For the three-dimensional companion problem, Kostitsyna, Löffler, Polishchuk and Staals prove NP-hardness and give a polynomial-time approximation scheme: for each fixed $\varepsilon>0$, a path with at most $(1+\varepsilon)$ times the minimum number of links can be found in polynomial time. In the plane, Mitchell, Polishchuk and Sysikaski prove that finding the exact link distance with unrestricted link directions is 3SUM-hard, even in a rectilinear domain. This reduction is not an unconditional quadratic time lower bound.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)
- [Approximation ratios](../../../approximation-algorithms/approximation-algorithms-and-approximation-ratios.md)
- [NP-hardness (definition)](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/canonical-machine-complexity/np-hard.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Minimize the number of segments, not Euclidean length. State which obstacle boundaries paths may touch.

## Sources

- [The Open Problems Project, problem 22](https://topp.openproblem.net/p22).
- Kostitsyna, Löffler, Polishchuk and Staals, [On the Complexity of Minimum-Link Path Problems](https://doi.org/10.4230/LIPIcs.SoCG.2016.49).
- Mitchell, Polishchuk and Sysikaski, [Minimum-link paths revisited](https://doi.org/10.1016/j.comgeo.2013.12.005).
