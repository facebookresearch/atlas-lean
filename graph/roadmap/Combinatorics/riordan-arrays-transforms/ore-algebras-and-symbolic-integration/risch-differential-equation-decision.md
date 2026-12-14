# Decision procedure for the Risch differential equation

Let $F$ be a level of a computable purely transcendental elementary differential tower over a computable constant field of characteristic $0$. Given $w,v\in F$, it is decidable whether the first-order linear differential equation

$$
\delta y+w y=v
$$

has a solution $y\in F$. The Risch differential-equation algorithm computes bounds for the normal and special parts of the denominator of $y$, bounds its degree in the top tower generator, and reduces the remaining unknown coefficients to finitely many parametric equations over the preceding level. When a solution exists, the recursion constructs it.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Normal and special denominators in monomial Hermite reduction](monomial-normal-special-hermite-reduction.md)

## Proof depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Normal and special denominators in monomial Hermite reduction](monomial-normal-special-hermite-reduction.md)

## Sources

- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 6 (§§6.1–6.6), <https://doi.org/10.1007/b138171>.
