# The canonical homomorphism to a congruence quotient

Let $R$ be a unital semiring, without assuming associativity or commutativity of multiplication. Given a congruence $C$ for addition and multiplication, write $R/C$ for the set of its equivalence classes with the operations induced from $R$. The **quotient homomorphism** is

$$
 q_C:R\longrightarrow R/C,\qquad x\longmapsto[x]_C.
$$

It preserves $0$ and $1$, as well as addition and multiplication; the quotient is by the relation $C$, with no choice of an ideal required.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter II, Definition 5.2, p. 36, and Definition 6.9, Theorem 6.10 and Definition 6.11, pp. 45–46, for the canonical map and operations on classes.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingCon.mk'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Congruence/Defs.lean#L497 "RingCon.mk'").
