# Extending a domain embedding by taking quotients

Let $D$ be an integral domain with field of fractions $K$, and let $u:D\to L$ be an injective unital ring homomorphism into a field $L$. The rule

$$
\frac{a}{b}\longmapsto\frac{u(a)}{u(b)}\qquad(a,b\in D,\ b\ne0)
$$

defines a field homomorphism $K\to L$ extending $u$.

## Sources

- The Stacks Project Authors, *The Stacks Project*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Fields, Example 9.3.4 (Tag 09FJ)](https://stacks.math.columbia.edu/tag/09FJ).
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, PreTeXt revision `a2ee960cb1dd024b791bb745289beab69316e22f`, [Integral Domains, Fields of Fractions, proof of the field-of-quotients theorem for an inclusion into a field](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L248-L281).
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsFractionRing.lift_mk'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/FractionRing.lean#L425 "IsFractionRing.lift_mk'").
