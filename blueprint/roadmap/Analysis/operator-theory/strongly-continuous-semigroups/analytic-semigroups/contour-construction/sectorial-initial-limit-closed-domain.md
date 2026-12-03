# Initial limits of the sectorial exponentials

For x∈E, S_A(t)x has a norm limit as t decreases to0 exactly when x∈closure D(A). In that case the limit is x.

## Proof sketch

For x∈D(A), subtract the scalar contour integral exp(tλ)/λ to obtain S_A(t)x-x=(2πi)^-1 integral_Γ exp(tλ)R_λ(A)Ax/λ. Its limit is0 by a right-annular contour closure, whose outer arc is O(1/R). Uniform boundedness extends the result to closure D(A). Conversely a limit y is in that closure because every positive-time value is in D(A). Commutation with R_1 gives R_1y=R_1x, since R_1x∈D(A) and its exponential tends to itself. Injectivity of R_1 gives y=x.

## Depends on

- [Exponential operators defined by a sectorial contour](sectorial-exponential-operators.md)

## Proof depends on

- [Uniform boundedness of the sectorial exponential operators](sectorial-exponential-uniform-bound.md)
- [Sectorial exponentials map into the operator domain](sectorial-domain-smoothing.md)
- [Banach-valued Cauchy theorem on a star-shaped domain](banach-cauchy-starshaped.md)
- [Scalar exponential Cauchy formula on a sectorial contour](sectorial-scalar-exponential-cauchy.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem2.23(c), contour subtraction and resolvent commutation, printed p.62.
