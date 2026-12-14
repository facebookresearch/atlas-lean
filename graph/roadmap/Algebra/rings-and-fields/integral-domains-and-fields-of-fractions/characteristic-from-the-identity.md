# The additive order of one determines the characteristic

Let $R$ be a ring with identity $1\ne0$. Its characteristic is the least positive integer $m$ for which $mr=0$ for every $r\in R$, or $0$ if there is no such integer. If $1$ has finite additive order $n$, the characteristic is $n$; if $1$ has infinite additive order, the characteristic is $0$.

## Remarks

Mathlib allows a nonassociative ring and uses the natural number $0$ for infinite additive order.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, PreTeXt revision `a2ee960cb1dd024b791bb745289beab69316e22f`, [Rings, definition of characteristic and lemma on the additive order of the identity (including its proof)](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/rings.xml#L576-L625).
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, PreTeXt revision `a2ee960cb1dd024b791bb745289beab69316e22f`, [Rings, convention for a ring with identity](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/rings.xml#L85-L88).
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CharP.addOrderOf_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L1447 "CharP.addOrderOf_one").
