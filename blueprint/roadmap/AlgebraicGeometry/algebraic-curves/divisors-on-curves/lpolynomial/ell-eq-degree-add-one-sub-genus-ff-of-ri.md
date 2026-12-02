# Riemann's equality in large degree, from Riemann–Roch

Let `F` be the function field of
a curve over `K`, and assume the Riemann–Roch
formula `ℓ(D) - ℓ(W - D) = deg D + 1 - g` for some divisor `W` and all `D`, with
`g = genusFF K F` (the hypothesis `hRR` of
`AlgebraicCurve.exists_LPolynomial_of_finite_of_riemannRoch`). Then every divisor `D` with
`deg D > 2g - 2` has `ℓ(D) = deg D + 1 - g`.

The proof: taking `D = 0` and `D = W` in the formula gives `deg W = 2g - 2`, so
`deg (W - D) < 0` and `ℓ(W - D) = 0`.

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, author's version (<https://www.jmilne.org/math/Books/ectext6.pdf>), Remark I.4.7, p. 33: "moreover, $W$ has degree $2g - 2$, and so equality holds in (6) if $\deg D > 2g - 2$". For the degree $2g - 2$ of a canonical divisor, which this proof derives from the hypothesis instead: The Stacks Project, Lemma 53.8.4 (Tag 0C1A).
