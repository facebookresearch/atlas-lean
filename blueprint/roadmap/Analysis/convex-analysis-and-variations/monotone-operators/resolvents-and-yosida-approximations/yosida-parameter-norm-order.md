# Norm order and distance bound for Yosida parameters

If 0<μ≤λ, then ||A_λx||≤||A_μx|| and ||A_λx-A_μx||²≤||A_μx||²-||A_λx||² for every x∈H.

## Proof sketch

Write r=||a_λ|| and s=||a_μ||. The preceding pairing bound and Cauchy–Schwarz give (r-s)(λr-μs)≤0. If r>s and λ≥μ, both factors are positive, a contradiction, so r≤s. Expanding ||a_λ-a_μ||² and using the pairing lower bound gives at most ((λ-μ)/(λ+μ))(s²-r²), which is at most s²-r². The case λ=μ is equality.

## Depends on

- [Yosida approximation of a maximal monotone relation](nonlinear-yosida-approximation.md)

## Proof depends on

- [Comparison of two Yosida parameters at one point](yosida-parameter-pairing-bound.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), Equation(1.6), printed p.179; checked norm-order consequence of the resolvent graph pairs.
