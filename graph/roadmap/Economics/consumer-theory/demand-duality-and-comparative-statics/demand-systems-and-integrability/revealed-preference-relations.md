# Revealed preference relations and GARP

Revealed preference relations turn finitely many observed price-quantity choices into comparisons between bundles. WARP and SARP as defined here are necessary for a unique-maximizer rationalization. GARP is necessary for rationalization by a locally nonsatiated preference even when maximizers are not unique.

**Setting.** Fix $n\ge1$ goods and a finite data set of observations $(p^t,x^t)$, $t=1,\dots,T$, with prices $p^t\in\mathbb{R}^n_{++}$ and chosen bundles $x^t\in\mathbb{R}^n_+$.

**Relations.** For these [demand observations](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/demand-data.md), [direct revealed preference](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/directly-revealed-preferred.md) $R^0$, [strict direct revealed preference](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/strictly-directly-revealed-preferred.md) $P^0$, their [transitive closure](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/revealed-preferred.md) $R$ and [GARP](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/garp.md) are those of the linked pages. The first two are used here also with an arbitrary bundle $x\in\mathbb{R}^n_+$ on the right: $x^t\,R^0\,x$ means $p^t\cdot x\le p^t\cdot x^t$ and $x^t\,P^0\,x$ means $p^t\cdot x<p^t\cdot x^t$. In this notation GARP says that $x^s\,R\,x^t$ implies $p^t\cdot x^t\le p^t\cdot x^s$.

**Definition (weak and strong axioms).**

- WARP: for all $s,t$ with $x^s\ne x^t$, $x^s\,R^0\,x^t$ implies that $x^t\,R^0\,x^s$ fails.
- SARP: for all $s,t$ with $x^s\ne x^t$, $x^s\,R\,x^t$ implies that $x^t\,R^0\,x^s$ fails.

SARP implies both WARP and GARP. For a demand function $x(p,m)$ the same relations are applied to all pairs of observations $(p,x(p,m))$ with $p\in\mathbb{R}^n_{++}$ and $m>0$, which defines the weak and strong axioms for demand functions.

## Depends on

- [Price–quantity demand observations](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/demand-data.md)
- [Direct revealed preference](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/directly-revealed-preferred.md)
- [Strict direct revealed preference](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/strictly-directly-revealed-preferred.md)
- [Revealed preference relation](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/revealed-preferred.md)
- [Generalized axiom of revealed preference (GARP)](../../../choice-and-utility/revealed-preference-and-afriat-s-theorem/garp.md)

## Proof depends on

None.

## Sources

- [Houthakker (1950), Revealed preference and the utility function, Economica 17](https://doi.org/10.2307/2549382)
- [Ville (1951), The existence-conditions of a total utility function, Review of Economic Studies 19](https://doi.org/10.2307/2295741)
- [Varian (1982), The nonparametric approach to demand analysis, Econometrica 50](https://doi.org/10.2307/1912771)
