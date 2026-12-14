# Uniqueness of extension to the field of fractions

Suppose $D$ is an integral domain, $K$ is its field of fractions and $u:D\to L$ is an injective unital ring homomorphism to a field. Write $\widetilde u:K\to L$ for the homomorphism defined on fractions by $a/b\mapsto u(a)/u(b)$. If $v:K\to L$ is a field homomorphism with $v(a/1)=u(a)$ for every $a\in D$, then $v=\widetilde u$.

## Sources

- The Stacks Project Authors, *The Stacks Project*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Fields, Example 9.3.4 (Tag 09FJ)](https://stacks.math.columbia.edu/tag/09FJ).
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of September 1, 2013, §2, (2.3), p. 7.
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsFractionRing.lift_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/FractionRing.lean#L366 "IsFractionRing.lift_unique").
