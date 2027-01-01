# Intersection with a conjugate under the two-copy word test

Let $G$ be a group, $C\le A\le G$ subgroups and $\theta\in G$ an
involution. Suppose $c\theta=\theta c$ for every $c\in C$. Assume the
following condition on words with exactly two occurrences of $\theta$:

$$
\theta a\theta\notin A\qquad\text{for every }a\in A\setminus C.
$$

Then the intersection of $A$ with its conjugate is precisely the
centralizer of $\theta$ in $A$, and both are $C$:

$$
A\cap\theta A\theta^{-1}=A\cap C_G(\{\theta\})=C.
$$

Equivalently, for $a,b,a',b'\in A$ the equality
$a\theta b=a'\theta b'$ holds exactly when there is a $c\in C$ with
$a=a'c$ and $b'=cb$. This test does not require any condition on
longer alternating words.

## Depends on

- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Conjugate subgroups](../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/conjugate-subgroups.md)
- [Centralizer of a subset of a group](../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)

## Proof depends on

None beyond the group axioms and the two hypotheses above.

## Expansion

Distinguish membership of a conjugate in $A$ from commutation with the
involution. For the equality of words, keep the order of the two factors
in $b'b^{-1}$.

## Sources

The intersection criterion is derived here from the two-copy word
hypothesis.
