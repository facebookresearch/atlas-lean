# A nonconstant function in $L(P)$ on a curve of genus $0$

Let `F` be a field
extension of `K` of genus `genusFF K F = 0`, and assume the Riemann–Roch formula
`ℓ(D) - ℓ(W - D) = deg D + 1 - g` for some divisor `W` and all `D` (the hypothesis `hRR` of
`AlgebraicCurve.exists_LPolynomial_of_finite_of_riemannRoch`). For a place `P` of degree $1$,
some `x ∈ L(P)`, a function with at most a simple pole at `P` and no other pole, is not a
constant. No curve hypothesis on `F / K` is needed; the classical statement, for the function
field of a curve of genus $0$ with a rational place, is the special case `IsCurveOver K F`.

The proof: the formula `hRR` at `D = P` gives `ℓ(P) = deg P + 1 - g + ℓ(W - P) ≥ 2`, while the
constants form a space of dimension $1$. (In genus $0$ the hypothesis `hRR` also gives
`ℓ(0) = 1`, so the constants are all of `L(0)`.)

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, author's version (<https://www.jmilne.org/math/Books/ectext6.pdf>), Theorem I.4.13, p. 37, and the argument in the proof of Proposition I.4.10, p. 35; The Stacks Project, Proposition 53.10.4 (Tag 0C6U), characterization of the projective line.
