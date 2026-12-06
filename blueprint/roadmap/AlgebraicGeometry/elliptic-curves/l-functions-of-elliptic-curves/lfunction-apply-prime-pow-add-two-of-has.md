# Hecke recursion for the L-function of a Weierstrass curve over ℚ at a prime of good reduction

**Hecke recursion for the L-function of a Weierstrass curve over ℚ at a prime of good
reduction.** Let `E` be a Weierstrass curve over `ℚ` (no hypothesis on the equation) and `p` a
prime (`Fact p.Prime`) such that the chosen minimal model of `E` over `ℤ_[p]`,
`(E.baseChange ℚ_[p]).minimal ℤ_[p]`, has good reduction. Then for every `r : ℕ` the coefficients
of the L-function satisfy
`E.LFunction (p ^ (r + 2)) = E.LFunction p * E.LFunction (p ^ (r + 1)) - p * E.LFunction (p ^ r)`.

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §4, p. 194 and Proposition 4.5, p. 198.
