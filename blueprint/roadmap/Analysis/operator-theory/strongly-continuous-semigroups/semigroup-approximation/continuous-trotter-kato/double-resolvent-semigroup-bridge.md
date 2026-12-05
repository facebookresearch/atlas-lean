# The double-resolvent bridge between approximating semigroups

For jointly stable generators and real λ>ω, write R_n=R_λ(A_n), R=R_λ(A). For w∈E and t≥0, R_n(T_n(t)-T(t))R w=integral_0^t T_n(t-s)(R_n-R)T(s)w ds.

## Proof sketch

Differentiate F(s)=T_n(t-s)R_nT(s)R w. Classical orbits and the bounded identity A_nR_n=λR_n-I give F'(s)=T_n(t-s)(R-R_n)T(s)w. Integrate from0 to t and use commutation of each semigroup with its own resolvent. The endpoint difference has the opposite sign, yielding the displayed formula.

## Depends on

- [Joint exponential stability bounds for an approximation family](joint-semigroup-stability.md)

## Proof depends on

- [Classical orbits of a C0 generator](../../analytic-semigroups/generator-characterizations/classical-generator-orbits.md)
- [A semigroup commutes with its Laplace resolvent](semigroup-resolvent-commutation.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version 19 March 2026, based on winter 2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem3.14, derivative identity controlling d-hat_(2,n), printed pp.84–85.
