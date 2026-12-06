# Nee Three Tip Likelihood

Explicit three-tip closed form of Nee, May and Harvey (1994b), Eq. (20), with the
root at age `x₂` and the remaining bifurcation at age `x₁`. Writing `r = b - d` and
`A(u) = b - d * exp (-r * u)`, it is
`2 * b * r^4 * exp (-r * (x₁ + 2*x₂)) / (A(x₁)^2 * A(x₂)^2)`.
This specifies the classical likelihood independently of the first-event tree density.

## Sources

- S. Nee, R. M. May and P. H. Harvey, "The reconstructed evolutionary process", Philosophical Transactions of the Royal Society of London B 344 (1994), 305–311, Eq. (20), specialized to three tips with both root lineages conditioned to survive; see also Soewongsono, Holland and O'Reilly (2022), Eq. (27). Real division is totalized outside the unequal-rate admissible domain.
