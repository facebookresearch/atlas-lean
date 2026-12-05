# Sectorial exponentials map into the operator domain

For t>0, S_A(t)E⊂D(A), AS_A(t)=(2πi)^-1 integral_Γ λ exp(tλ)R_λ(A)dλ, and ||AS_A(t)||≤C/t. For x∈D(A), AS_A(t)x=S_A(t)Ax.

## Proof sketch

Truncated contour integrals take values in the complete graph domain. Apply A using AR_λ=λR_λ-I. The integral of exp(tλ) on Γ is0 by the exponential antiderivative and decay at the ray endpoints. Both truncated operator integrals converge in norm, so closedness of A gives domain membership and the displayed formula. With r=1/t, the ray and arc majorants for λR_λ yield C/t. Resolvent commutation on D(A) gives the final identity.

## Depends on

- [Exponential operators defined by a sectorial contour](sectorial-exponential-operators.md)

## Proof depends on

- [Absolute bounds for the sectorial exponential integral](sectorial-contour-absolute-bounds.md)
- [A closed operator has a complete graph-norm domain](../sectorial-resolvents/closed-operator-graph-domain-complete.md)
- [Holomorphy of a closed-operator resolvent](../sectorial-resolvents/closed-operator-resolvent-holomorphic.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem2.23(b), equation(2.18) and full closed-operator argument, printed pp.61–62.
