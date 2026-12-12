# The canonical map into the field of fractions is injective

For an integral domain $D$, let $K$ be its field of fractions. The ring map $\iota:D\to K$ that sends $a$ to the fraction $a/1$ is injective.

## Remarks

The general Mathlib statement is about the canonical map from a commutative ring to its localization at all non-zero-divisors; the target need not be a field.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, PreTeXt revision `a2ee960cb1dd024b791bb745289beab69316e22f`, [Integral Domains, Fields of Fractions, first part of the proof of the field-of-quotients theorem](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L225-L240).
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of September 1, 2013, §2, (2.3), p. 7.
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsFractionRing.injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/FractionRing.lean#L144 "IsFractionRing.injective").
