# Neumann-series inversion for bounded operators

If B∈B(E) on a complex Banach space satisfies ||B||<1, then I-B is invertible and (I-B)^-1=sum_(n≥0) B^n in operator norm, with inverse norm at most1/(1-||B||).

## Proof sketch

The geometric norm bound makes the power series Cauchy in the complete operator space. Multiplying finite sums on either side by I-B gives I-B^(N+1). The remainder tends to zero, and continuity of composition proves that the series is the two-sided inverse. Summing the scalar geometric bound gives the norm estimate.

## Depends on

- [Bounded linear operators between normed spaces](../../../bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Proof depends on

- [Continuous semilinear maps into a complete codomain are complete](../../../bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Remark1.16(c), Neumann resolvent series(1.5), printed p.10; direct complete-operator geometric-series input.
