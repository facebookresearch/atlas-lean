# Risch differential equation in an elementary differential tower

Let $K$ be a computable field of characteristic $0$ with effective arithmetic, polynomial factorization, and linear-independence testing over $\mathbb Q$ in $\overline K$. Let $F$ be a level of a purely transcendental elementary differential tower over $K(x)$ with constant field $C_F=K$. Given $w,v\in F$, it is decidable whether the first-order linear differential equation

$$
\delta y+w y=v
$$

has a solution $y\in F$, and the Risch differential-equation algorithm computes one when it exists.

## Expansion

The solver for this problem in a purely transcendental elementary tower should be expanded into:

1. one-step denominator and degree bounds for primitive and hyperexponential monomial extensions, with every required lower-field integration hypothesis stated explicitly;
2. the parametric Risch differential equation and parametric logarithmic-derivative problem used by the cancellation cases; and
3. the mutual induction that solves those parameter problems together with integration and limited integration down the tower.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

- [Normal and special denominators in monomial Hermite reduction](monomial-normal-special-hermite-reduction.md)

## Sources

- R. H. Risch, "The solution of the problem of integration in finite terms," *Bull. Amer. Math. Soc.* 76 (1970), 605–608 (p. 606), <https://doi.org/10.1090/S0002-9904-1970-12454-5>.
- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 6 (§§6.1–6.6) and Chapter 7 (§§7.1–7.3), <https://doi.org/10.1007/b138171>.
