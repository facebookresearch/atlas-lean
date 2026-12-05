# Weak holomorphy of a Banach-valued function implies norm holomorphy

For complex Banach Y, open U⊂C and g:U→Y, if L(g(z)) is holomorphic for every bounded complex linear L:Y→C, then g is complex differentiable in norm on U.

## Proof sketch

On a compact circle the scalar coefficients are bounded for every L. Uniform boundedness applied to their evaluations on the complete dual makes ||g|| bounded there. Scalar Cauchy’s formula gives a uniform norm estimate for the difference of the quotients q_h=(g(z+h)-g(z))/h: for small h,k, ||q_h-q_k||≤C|h-k|, by the Hahn–Banach norming-functional theorem. Thus q_h is Cauchy as h→0 and has a limit in complete Y. The scalar formula identifies all its coefficients with the scalar derivative, proving the norm derivative. This works on each local disk.

## Depends on

- [Continuous dual of a topological module](../../../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../../bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [Continuous semilinear maps into a complete codomain are complete](../../../../bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md)
- [A continuous dual functional norms a nonzero vector](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/norming-continuous-dual-functional.md)
- [Banach-valued Cauchy integral formula](../../../../strongly-continuous-semigroups/analytic-semigroups/contour-construction/banach-cauchy-integral-formula.md)
- [A circle as a closed path](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/native-circle-path.md)
- [Winding of a circle about an interior point](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/native-circle-path-interior-winding.md)
- [Is Piecewise C1 circle Path](../../../../../complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-circle-path.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), III Theorem 1.37, complete Cauchy difference-quotient proof, p. 139.
