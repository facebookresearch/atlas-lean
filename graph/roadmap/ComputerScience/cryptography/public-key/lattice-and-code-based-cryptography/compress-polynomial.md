# ML-KEM compression of a polynomial class

For nonzero `q`, `n > 0` and natural width
`d`, take the canonical remainder of the input class modulo `X^n + 1` and compress its
coefficients at indices `0, …, n - 1`. The output is a length-`n` vector of residues modulo
`2^d`. See FIPS 203, §2.4.4, Eqs. (2.4)–(2.5), and §2.4.8, Eq. (2.15), at `n = 256`.
