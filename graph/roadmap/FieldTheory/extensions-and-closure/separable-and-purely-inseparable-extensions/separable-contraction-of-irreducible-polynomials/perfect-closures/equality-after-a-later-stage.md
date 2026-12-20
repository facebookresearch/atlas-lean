# Equality in the perfect closure at a sufficiently late stage

Let $R$ be a commutative ring with identity of prime characteristic $p$. Write $[n,a]$ for the class of $a\in R$ at stage $n\geq0$ of its perfect closure, formed by using $a\mapsto a^p$ from one stage to the next. Let $F^j$ denote $j$ iterations of $a\mapsto a^p$, with $F^0$ the identity. For $m,n\geq0$ and $a,b\in R$,

$$
 [m,a]=[n,b]\quad\Longleftrightarrow\quad
 \exists k\geq0,\qquad F^{n+k}(a)=F^{m+k}(b)\quad\text{in }R.
$$

The two sides of the equality in $R$ are the entries transported to the same stage $m+n+k$. The test does not cancel the final $k$ iterates.

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, (4.7), p. 12, for the Frobenius transitions. The displayed indices specify a common later stage in this system.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00D6](https://stacks.math.columbia.edu/tag/00D6), Lemma 10.8.3(1), the equality criterion in the underlying directed system of modules.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PerfectClosure.mk_eq_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean#L317 "PerfectClosure.mk_eq_iff").
