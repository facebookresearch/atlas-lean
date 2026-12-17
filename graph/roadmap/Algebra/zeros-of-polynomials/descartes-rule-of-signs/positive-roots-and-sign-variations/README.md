# Positive roots and coefficient sign variations

Let $R$ be a commutative ring with identity and a strict linear ring order, and let $P\in R[X]$. Let $Z_+(P)$ count the positive entries of the root multiset of $P$ **in $R$**, with repetitions. Let $V(P)$ count adjacent sign changes in the coefficient list after removal of zeros. Then

$$Z_+(P)\le V(P).$$

For $P=0$ the root multiset in this statement is empty by convention, so both sides are zero. This convention is about the multiset, not the set of points where the zero polynomial evaluates to zero.

## Idea

Removing a positive root lowers the number of positive roots, counted with multiplicity. The associated positive linear factor increases coefficient sign variation by at least one.

## Statements

- [Positive roots counted with multiplicity are bounded by coefficient sign variation](positive-root-count.md)
- [Sign variations of a polynomial with zero coefficients omitted](coefficient-sign-variation.md) — defines the integer bounding the root count.
- [How removing the leading term changes sign variation](deleting-the-leading-term.md) — tracks the variation after removing a coefficient.
- [Left multiplication by a nonzero constant preserves sign variation](nonzero-constant-scaling.md) — removes an irrelevant common scalar from the coefficient signs.
- [A monic linear factor with positive root increases coefficient sign variation](positive-linear-factor.md) — relates one positive root to an increase in variation.
