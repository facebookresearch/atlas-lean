# Swapping the arguments and sizes of a resultant

For a commutative ring $R$ with identity, $f,g\in R[X]$ and any natural numbers $m,n$, the resultants defined by Sylvester determinants of the indicated sizes satisfy

$$
\operatorname{Res}_{m,n}(f,g)=(-1)^{mn}\operatorname{Res}_{n,m}(g,f).
$$

The sizes need not equal the degrees.

## Sources

- Mathlib, [`Polynomial.resultant_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L149-L151), with [`Polynomial.resultant`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L131-L132).
