# Multiplication of representatives at different Frobenius stages

Let $R$ be a commutative ring with identity of prime characteristic $p$. Write $[n,a]$ for the class of $a\in R$ at stage $n\geq0$ of its perfect closure, formed by using $a\mapsto a^p$ from one stage to the next. Let $F^j$ denote $j$ iterations of $a\mapsto a^p$, with $F^0$ the identity. For arbitrary $m,n\geq0$ and $a,b\in R$, multiplication is given by

$$
 [m,a]\,[n,b]=[m+n,\ F^n(a)F^m(b)].
$$

Both factors on the right have first been transported to stage $m+n$; the product inside the brackets is taken in $R$.

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, (4.7), p. 12, for the colimit of rings with Frobenius as transition map. The pinned formula uses stage $m+n$ for the product.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PerfectClosure.mk_mul_mk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean#L147 "PerfectClosure.mk_mul_mk").
