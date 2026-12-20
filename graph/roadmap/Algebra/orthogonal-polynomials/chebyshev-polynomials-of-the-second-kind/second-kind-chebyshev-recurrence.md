# Second-kind Chebyshev polynomials at integer indices

Let $R$ be a commutative ring with identity. The second-kind Chebyshev polynomials $U_j\in R[X]$ for $j\in\mathbb Z$ are defined by $U_0=1$, $U_1=2X$ and the recurrence

$$
U_{j+2}=2XU_{j+1}-U_j\qquad(j\in\mathbb Z).
$$

For negative indices use the same recurrence backwards.

## Sources

- Mathlib, [`Polynomial.Chebyshev.U`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L263-L268), with [`Polynomial.Chebyshev.U_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L288), [`Polynomial.Chebyshev.U_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L291) and [`Polynomial.Chebyshev.U_add_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L271-L273).
- Jemal Gishe and Mourad E. H. Ismail, [*Resultants of Chebyshev Polynomials*](https://doi.org/10.4171/ZAA/1368), *Zeitschrift für Analysis und ihre Anwendungen* **27** (2008), no. 4, 499–508, §2, (2.1), p. 501, for the classical nonnegative indices.
