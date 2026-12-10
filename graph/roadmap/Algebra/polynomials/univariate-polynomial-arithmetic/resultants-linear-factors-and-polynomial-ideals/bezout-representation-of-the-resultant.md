# A Bézout identity for the resultant

Let $R$ be a commutative ring with identity, and let $f,g\in R[X]$. Fix $m\geq d(f)$ and $n\geq d(g)$, where $d$ uses degree zero for the zero polynomial. Assume $m>0$ or $n>0$. There are $u,v\in R[X]$ with $\deg u<n$ and $\deg v<m$ such that

$$
fu+gv=\operatorname{Res}_{m,n}(f,g)
$$

as polynomials, with the right-hand side constant. In the strict degree bounds on $u,v$, the zero polynomial has degree $-\infty$; in particular a bound $\deg u<0$ forces $u=0$.

## Sources

- B. Hassett, [*Introduction to Resultants*](https://www.math.brown.edu/bhassett/teaching/465spring02/465lec11.pdf), Math 465, Lecture 11 (8 February 2002), Corollary 11.5 and its proof, pp. 3–4, for representing the universal resultant in the ideal of its input polynomials and specializing over a field. The two strict bounds on the multipliers and the arbitrary-ring statement are not asserted there.
- Pinned Mathlib: [Polynomial.exists_mul_add_mul_eq_C_resultant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L878 "Polynomial.exists_mul_add_mul_eq_C_resultant").
