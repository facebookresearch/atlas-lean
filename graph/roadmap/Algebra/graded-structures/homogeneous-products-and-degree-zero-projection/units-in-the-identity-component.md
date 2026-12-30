# Units and nilpotent elements in the identity component of a graded ring

Let $M$ be a monoid with identity $1_M$, and let $R$ be a ring with identity, not necessarily commutative, whose additive group is the direct sum of subgroups $R_a$, $a\in M$, with $R_aR_b\subseteq R_{ab}$ for all $a,b\in M$. Suppose that $1\in R_{1_M}$, so that $R_{1_M}$ is a subring with the same identity. For $x\in R_{1_M}$:

1. $x$ is a [unit](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) of $R$ if and only if it is a unit of $R_{1_M}$. So the inverse in $R$ of an element of $R_{1_M}$, when it exists, lies in $R_{1_M}$.
2. $x$ is nilpotent in $R$ if and only if it is nilpotent in $R_{1_M}$.

The hypothesis $1\in R_{1_M}$ holds [if $ac=bc$ implies $a=b$ in $M$](the-identity-lies-in-the-identity-component.md). The projection of $R$ onto $R_{1_M}$ does not have to be multiplicative.

## Depends on

- [Internal direct sum decompositions](../internal-direct-sum-decompositions/statement.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Subring containing the identity](../../rings-and-fields/subring-with-identity.md)

## Proof depends on

- [Internal direct sum decompositions](../internal-direct-sum-decompositions/statement.md), for the comparison of components
- [Uniqueness of inverse data in a monoid](../../../GroupTheory/semigroups-and-monoids/commutation-ideals-and-units/a-chosen-inverse-for-a-fixed-element/uniqueness-of-inverse-data-in-a-monoid.md), for the inverse in $R$ as the inverse in $R_{1_M}$

## Expansion

Compare the first statement with the cited section, where the grading is by a group. The proof reads off the component of degree $1_M$ in $xw=1=wx$.

## Sources

- C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics 1836, Springer, 2004, §1.1 (not read; unverified): background, for units in rings graded by a group.
- The statement for monoids and the proof are derived here.
