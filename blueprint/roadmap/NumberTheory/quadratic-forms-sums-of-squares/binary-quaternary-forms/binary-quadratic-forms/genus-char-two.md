# The $2$-adic genus character of a discriminant

For an integer $D$ with $D \equiv 0
\pmod 4$, the value at $r$ is $\chi_4(r)$ if $D/4 \equiv 3 \pmod 4$, $\chi_8(r)$ if
$D/4 \equiv 2 \pmod 8$, and $\chi_8'(r)$ if $D/4 \equiv 6 \pmod 8$; in every other case the value
is $1$. Here $\chi_4(r) = \left(\frac{-1}{r}\right)$, $\chi_8(r) = \left(\frac{2}{r}\right)$ and
$\chi_8'(r) = \left(\frac{-2}{r}\right)$ for odd $r$ (Mathlib's `ZMod.χ₄`, `ZMod.χ₈`,
`ZMod.χ₈'`, which vanish at even $r$).

## Sources

- Knapp, *Advanced Algebra* (digital second edition, 2016), Chapter I, the genus characters defined before Problem 35, p. 74, which for even $D$ are $\xi(r) = \left(\frac{-1}{r}\right)$ if $D/4 \equiv 3 \pmod 4$, $\eta(r) = \left(\frac{2}{r}\right)$ if $D/4 \equiv 2 \pmod 8$, and $\xi(r)\eta(r) = \left(\frac{-2}{r}\right)$ if $D/4 \equiv 6 \pmod 8$; and Problem 38, p. 75: "If D is even, let α be ξ if D/4 ≡ 3 mod 4, η if D/4 ≡ 2 mod 8, and ξ η if D/4 ≡ 6 mod 8." The value `1` for odd $D$ is a convention of this definition.
