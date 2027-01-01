# The identity of a graded ring lies in the identity component

Let $M$ be a monoid with identity $1_M$ in which $ac=bc$ implies $a=b$. Let $R$ be a ring with identity, not necessarily commutative, whose additive group is the direct sum of subgroups $R_a$, $a\in M$, with $R_aR_b\subseteq R_{ab}$ for all $a,b\in M$. Then $1\in R_{1_M}$. Hence $R_{1_M}$ is a subring of $R$ that contains the identity of $R$, and $R_{1_M}R_a\subseteq R_a$ and $R_aR_{1_M}\subseteq R_a$ for every $a\in M$.

The cancellation hypothesis cannot be dropped: there are a monoid $M$ with two elements and a decomposition of the ring $\mathbb Z$ that satisfy the other hypotheses, with $1\notin R_{1_M}$.

## Depends on

- [Internal direct sum decompositions](../internal-direct-sum-decompositions/statement.md)
- [Ring with identity](../../rings-and-fields/ring-with-identity.md)
- [Subring containing the identity](../../rings-and-fields/subring-with-identity.md)

## Proof depends on

- [Internal direct sum decompositions](../internal-direct-sum-decompositions/statement.md), for the comparison of components

## Expansion

Compare the statement with the cited section, where the grading is by a group. The proof multiplies the decomposition of $1$ by a homogeneous element.

## Sources

- C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics 1836, Springer, 2004, §1.1 (not read; unverified): background, for rings graded by a group.
- The statement for monoids with cancellation, its sharpness and the proof are derived here.
