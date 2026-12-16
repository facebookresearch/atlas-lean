# Fraction classes of an integral domain form a field

Take an integral domain $D$. Write $[a,b]$ for the class of a pair of elements of $D$ with $b\ne0$, identifying $(a,b)$ with $(c,d)$ exactly when $ad=bc$. With the operations

$$
[a,b]+[c,d]=[ad+bc,bd],\qquad [a,b][c,d]=[ac,bd],
$$

these classes form a field, called the field of fractions of $D$ and denoted by $\operatorname{Frac}(D)$.

## Remarks

The field structure is on [the localization at the non-zero-divisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/FractionRing.lean#L744 "FractionRing"). For that model, see the [cross-product criterion for the relation on pairs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Basic.lean#L651 "Localization.r_iff_of_le_nonZeroDivisors").

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, PreTeXt revision `a2ee960cb1dd024b791bb745289beab69316e22f`, [Integral Domains, Fields of Fractions, the relation on pairs](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L68-L82).
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, PreTeXt revision `a2ee960cb1dd024b791bb745289beab69316e22f`, [Integral Domains, Fields of Fractions, lemma on the field structure and the following naming convention](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L160-L208).
- The Stacks Project Authors, *The Stacks Project*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Fields, Example 9.3.4 (Tag 09FJ)](https://stacks.math.columbia.edu/tag/09FJ).
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [FractionRing.field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/FractionRing.lean#L765 "FractionRing.field").
