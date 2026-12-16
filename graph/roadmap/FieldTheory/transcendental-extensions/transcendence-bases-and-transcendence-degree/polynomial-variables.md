# The variables of a polynomial algebra are algebraically independent

Let $R$ be a commutative ring with identity and $I$ any index set. Inside the polynomial algebra $R[X_i\mid i\in I]$, the family $(X_i)_{i\in I}$ is algebraically independent over $R$. Infinitely many available variables are allowed: each individual polynomial still involves only finitely many of them.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §(1.3), p. 2, for the universal property of a polynomial algebra on an arbitrary index set. Here we apply it with the identity coefficient map and each variable sent to itself.
- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), 2013/14, Example 11.26(b), pp. 102–103, for the independence of finitely many indeterminates over a field. The pinned statement does not require a field or a finite index set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.algebraicIndependent_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Basic.lean#L135 "MvPolynomial.algebraicIndependent_X").
