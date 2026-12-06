# Homotopy groups of a based space

For n≥0, pi_n(X,x_0) is the quotient of maps (I^n,boundary I^n)→(X,x_0) by boundary-fixed continuous homotopies. Use the existing HomotopyGroup.Pi n X x_0. At n=0 this is the pointed set of path components; for n≥1 it is a group and for n≥2 it is abelian. The pinned multiplicative convention [p]*[q] traverses q followed by p, as in HomotopyGroup.mul_spec. Sphere representatives are the separate comparison theorem.

## Informally uses

- [Homotopies fixing the basepoint](../based-spaces-and-maps/homotopy-products-and-retracts/based-homotopy.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.1, pp. 339–343.
- Mathlib, HomotopyGroup.Pi at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/HomotopyGroup.lean), HomotopyGroup.Pi, group, commGroup, pi0EquivZerothHomotopy and mul_spec.
