# A local holomorphic fundamental operator has two holomorphic inverse products

Let E be a complex Banach space, O⊂C open, z0∈O, and Q:O→L(E) operator-norm holomorphic. On a sufficiently small disk B(z0,r)⊂O there are holomorphic U,V in L(E) with U(z0)=V(z0)=I, U_prime=QU, V_prime=-VQ and VU=UV=I. Thus U is invertible with holomorphic inverse V.

## Proof sketch

Apply the local vector equation in the complete operator space to left multiplication by Q and to right multiplication by -Q. The derivative of VU is zero, and its initial value is I, so uniqueness for the zero-coefficient equation gives VU=I. The product Z=UV solves Z_prime=QZ-ZQ, a linear equation on L(E) with locally bounded coefficient norm at most 2||Q||. The constant I solves the same equation and initial condition, so uniqueness gives UV=I independently. No one-sided inverse is silently promoted to a two-sided inverse in an infinite-dimensional space.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)

## Proof depends on

- [A bounded holomorphic linear vector equation has a unique local holomorphic solution](local-holomorphic-linear-vector-ode.md)
- [Continuous semilinear maps into a complete codomain are complete](../../../../bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §4.2 equations (4.9)–(4.14) and the separate infinite-dimensional right-inverse argument, printed pp. 100–101.
