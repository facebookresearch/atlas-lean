# Uniform convergence on compact sets from bounded strong convergence

For normed spaces E,F over R or C, if B_n:E→F are bounded linear maps with sup_n||B_n||<infinity and B_nx→Bx for every x, then B is bounded linear and sup_(x∈K)||B_nx-Bx||→0 for every norm-compact K⊂E.

## Proof sketch

Pointwise convergence preserves addition and scalar multiplication, and the common operator bound gives ||Bx||≤C||x||, so B is bounded linear without completeness of F. A finite δ-net in K reduces the estimate to finitely many convergent vectors. The residual is bounded by (sup_n||B_n||+||B||)δ. Choose δ first and then n.

## Depends on

- [Bounded linear operators between normed spaces](../../../bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version 19 March 2026, based on winter 2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem3.14 proof, the compact-orbit convergence steps, printed pp.84–85.
