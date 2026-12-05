# Rules for integrals

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object of $\mathcal E$ satisfying the
Kock–Lawvere axiom and equipped with a preorder $\leq$ compatible with its ring
structure, satisfying the integration axiom. Then:

1. for $a\leq b$, $\int_a^bf(t)\,dt$ depends $R$-linearly on $f$;
2. for $a\leq b\leq c$, $\int_a^bf(t)\,dt+\int_b^cf(t)\,dt=\int_a^cf(t)\,dt$;
3. for $a\leq b$, $a_1\leq b_1$ and $\varphi:[a,b]\to[a_1,b_1]$ with $\varphi(a)=a_1$ and
   $\varphi(b)=b_1$, and for $f:[a_1,b_1]\to R$,
   $\int_{a_1}^{b_1}f(t)\,dt=\int_a^bf(\varphi(s))\,\varphi'(s)\,ds$.

## Depends on

- [Primitives on closed intervals](primitives-on-closed-intervals.md)

## Proof depends on

- [Rules of differentiation](../../kock-lawvere-axiom/the-kock-lawvere-axiom/rules-of-differentiation.md)
- [The fundamental theorem of calculus](fundamental-theorem-of-calculus.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.13, (13.4), (13.5) and (13.7), quoted there from Kock–Reyes. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- A. Kock and G. E. Reyes, Models for synthetic integration theory, *Math. Scand.* 48 (1981), 145–152 (reference [44] of Kock's book).
