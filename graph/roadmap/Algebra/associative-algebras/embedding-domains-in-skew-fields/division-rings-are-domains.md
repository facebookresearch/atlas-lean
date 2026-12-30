# Every division ring is a domain

Let $D$ be a ring with $1\ne 0$ in which each nonzero element has a two-sided multiplicative inverse. Multiplication need not be commutative. Then $D$ is a [domain](../../rings-and-fields/domain.md): for $a,b,c\in D$ with $a\ne 0$, both $ab=ac\implies b=c$ and $ba=ca\implies b=c$ hold. Equivalently, for $x,y\in D$, the equality $xy=0$ implies $x=0$ or $y=0$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib.Algebra.Field.Basic`, `DivisionRing.isDomain` (line 131), and `Mathlib.Algebra.Ring.Basic`, `isDomain_iff_noZeroDivisors_and_nontrivial` (line 245).
