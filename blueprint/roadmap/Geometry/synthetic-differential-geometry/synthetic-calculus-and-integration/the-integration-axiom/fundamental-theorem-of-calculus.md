# The fundamental theorem of calculus

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object of $\mathcal E$ satisfying the
Kock–Lawvere axiom and equipped with a preorder $\leq$ compatible with its ring
structure, satisfying the integration axiom. Then:

1. for every $h:[0,1]\to R$, $\int_0^1h'(t)\,dt=h(1)-h(0)$;
2. for $a\leq b$ and $f:[a,b]\to R$, the map $h:[a,b]\to R$, $h(s)=\int_a^sf(t)\,dt$, satisfies
   $h'=f$.

## Depends on

- [The integration axiom](integration-axiom.md)
- [Primitives on closed intervals](primitives-on-closed-intervals.md)

## Proof depends on

- [Rules of differentiation](../../kock-lawvere-axiom/the-kock-lawvere-axiom/rules-of-differentiation.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.13, (13.3) and (13.6). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- A. Kock and G. E. Reyes, Models for synthetic integration theory, *Math. Scand.* 48 (1981), 145–152 (reference [44] of Kock's book, for (13.6)).
