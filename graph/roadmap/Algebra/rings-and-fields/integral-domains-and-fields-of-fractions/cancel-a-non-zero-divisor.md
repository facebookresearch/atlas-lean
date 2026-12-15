# Cancellation by a nonzero element that is not a zero divisor

Let $a$ be a nonzero element of a commutative ring $R$ with identity. Suppose that no nonzero element of $R$ has product zero with $a$. Then multiplication by $a$ is injective: for $b,c\in R$, the equality $ab=ac$ forces $b=c$.

## Remarks

The Mathlib statement allows noncommutative rings. Its hypothesis is that $ax=0$ implies $x=0$; its conclusion is an equivalence between $ab=ac$ and $b=c$.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §7.1.2, Theorem 7.3, p. 171; Definition 7.1, p. 166, specifies the ring convention.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, PreTeXt revision `a2ee960cb1dd024b791bb745289beab69316e22f`, [Rings, definition following the example of residue classes](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/rings.xml#L157-L162).
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [mul_cancel_left_mem_nonZeroDivisorsLeft](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/NonZeroDivisors.lean#L95 "mul_cancel_left_mem_nonZeroDivisorsLeft").
