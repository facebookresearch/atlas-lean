# Addition of representatives at different Frobenius stages

Let $R$ be a commutative ring with identity of prime characteristic $p$. Write $[n,a]$ for the class of $a\in R$ at stage $n\geq0$ of its perfect closure, formed by using $a\mapsto a^p$ from one stage to the next. Let $F^j$ denote $j$ iterations of $a\mapsto a^p$, with $F^0$ the identity. For arbitrary $m,n\geq0$ and $a,b\in R$, addition is given by

$$
 [m,a]+[n,b]=[m+n,\ F^n(a)+F^m(b)].
$$

The entries on the right are added in the copy of $R$ at stage $m+n$.

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, (4.7), p. 12, for the ring colimit with Frobenius transitions; the pinned formula makes the choice of stage explicit.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00D6](https://stacks.math.columbia.edu/tag/00D6), Lemma 10.8.3(2), for adding representatives in the underlying additive system at a common stage.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PerfectClosure.mk_add_mk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean#L215 "PerfectClosure.mk_add_mk").
