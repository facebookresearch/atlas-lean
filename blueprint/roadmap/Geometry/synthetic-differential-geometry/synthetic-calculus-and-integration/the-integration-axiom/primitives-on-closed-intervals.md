# Primitives on closed intervals

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object of $\mathcal E$ satisfying the
Kock–Lawvere axiom and equipped with a preorder $\leq$ compatible with its ring
structure, satisfying the integration axiom; assume moreover
that $\mathcal E$ is stably cartesian closed, as the categorical interpretation requires. Then for all
$a\leq b$ and every map $f:[a,b]\to R$ there is a unique $g:[a,b]\to R$ with $g'=f$ and $g(a)=0$. One
defines $\int_a^bf(t)\,dt:=g(b)$; for $[a,b]=[0,1]$ this agrees with the integral given by the
integration axiom.

## Depends on

- [The integration axiom](integration-axiom.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.13, Theorem 13.2 and the definition of $\int_a^b$
  following it; the footnote to Proposition 13.1, by which the categorical interpretation of
  Proposition 13.1 and of the rest of §I.13 needs a stably cartesian closed base category.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- A. Kock and G. E. Reyes, Models for synthetic integration theory, *Math. Scand.* 48 (1981), 145–152 (reference [44] of Kock's book, for the proof).
