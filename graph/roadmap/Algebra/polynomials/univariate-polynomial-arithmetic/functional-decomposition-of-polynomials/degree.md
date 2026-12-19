# Natural degree is multiplicative under polynomial composition

Let $R$ be a unital semiring with no zero divisors: $ab=0$ implies $a=0$ or $b=0$. For a polynomial $H\in R[X]$ let $d(H)$ be its degree if $H\ne0$, and put $d(0)=0$. For all $P,Q\in R[X]$,

$$d(P\circ Q)=d(P)\,d(Q).$$

Multiplication in $R$ need not commute. There is no assumption that $0\ne1$ or that either polynomial has positive degree.

## Sources

- Mark Giesbrecht, [*Some Results on the Functional Decomposition of Polynomials*](https://arxiv.org/pdf/1004.5433v1), arXiv:1004.5433v1, introduction, p. 6, the product of the factor degrees for composition over a field.
- Michael E. Zieve and Peter Müller, [*On Ritt’s polynomial decomposition theorems*](https://arxiv.org/pdf/0807.3578v1), arXiv:0807.3578v1, §2.2, pp. 8–9, for the degrees of factors in complex polynomial decompositions. The formal statement allows a semiring with no zero divisors and uses natural degree at zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.natDegree_comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Lemmas.lean#L372 "Polynomial.natDegree_comp").
