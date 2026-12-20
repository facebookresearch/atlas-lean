# Parity of the second-kind Chebyshev polynomials

Let $R$ be a commutative ring with identity. Let $U_0=1$, $U_1=2X$ and $U_{j+2}=2XU_{j+1}-U_j$ in $R[X]$. For each $n\in\mathbb N$ and $x\in R$,

$$
U_n(-x)=(-1)^nU_n(x).
$$

## Sources

- Mathlib, [`Polynomial.Chebyshev.U_eval_neg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L445-L447), with [`Polynomial.Chebyshev.U`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L263-L268), [`Polynomial.eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L249-L250), [`Int.negOnePow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/NegOnePow.lean#L27) and [`Int.cast_negOnePow_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/NegOnePow.lean#L108-L109).
- Jemal Gishe and Mourad E. H. Ismail, [*Resultants of Chebyshev Polynomials*](https://doi.org/10.4171/ZAA/1368), *Zeitschrift für Analysis und ihre Anwendungen* **27** (2008), no. 4, 499–508, proof of Theorem 2.1, p. 502, for the classical polynomials.
