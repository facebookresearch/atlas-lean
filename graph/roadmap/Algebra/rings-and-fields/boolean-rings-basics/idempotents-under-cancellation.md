# Idempotents in a monoid with zero and left cancellation away from zero

Let $M$ be a monoid with an absorbing zero in which $ax=ay$ implies $x=y$ whenever $a\ne0$. An element $u\in M$ satisfies $u^2=u$ if and only if $u=0$ or $u=1$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (2.19), solution p. 165, for the zero-or-one implication in a Boolean prime quotient, which is a domain; the source does not state the theorem for arbitrary monoids.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIdempotentElem.iff_eq_zero_or_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Idempotent.lean#L37 "IsIdempotentElem.iff_eq_zero_or_one").
