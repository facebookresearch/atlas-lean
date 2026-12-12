# The equality test over a reduced base ring

Let $R$ be a reduced commutative ring with identity of prime characteristic $p$; reduced means that zero is its only nilpotent element. Write $[n,a]$ for the class of $a\in R$ at stage $n\geq0$ of its perfect closure, formed by using $a\mapsto a^p$ from one stage to the next. Let $F^j$ denote $j$ iterations of $a\mapsto a^p$, with $F^0$ the identity. For all $m,n\geq0$ and $a,b\in R$,

$$
 [m,a]=[n,b]\quad\Longleftrightarrow\quad F^n(a)=F^m(b)\quad\text{in }R.
$$

Here the single common stage $m+n$ suffices; no extra iteration is needed. The ring need not be a domain.

## Related results

- [Injectivity of Frobenius iterates in a reduced ring](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/reduced-rings.md)

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, (4.7), p. 12, for the stages, and Example 4.24, p. 16, for their root interpretation over a domain. The pinned equality test applies to every reduced base ring, including ones with zero divisors.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PerfectClosure.eq_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean#L456 "PerfectClosure.eq_iff").
