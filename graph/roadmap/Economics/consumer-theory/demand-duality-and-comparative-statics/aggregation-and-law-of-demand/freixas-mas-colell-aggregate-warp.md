# Freixas-Mas-Colell aggregate weak axiom

Aggregate demand of households with a common demand function satisfies the weak axiom for every income distribution essentially only when Engel curves are affine; for given distributions, dispersion conditions on Engel curves suffice.

**Setting.** All households share a $C^1$, unique-maximizer Marshallian demand $f(p,m)$, $p\in\mathbb{R}^n_{++}$, $m$ in an open interval $I\subseteq(0,\infty)$. For incomes $m^1,\dots,m^H\in I$ fixed independently of prices, aggregate demand $F(p)=\sum_hf(p,m^h)$ satisfies $p\cdot F(p)=M=\sum_hm^h$. It satisfies the weak axiom at fixed total income if $p\cdot F(q)\le M$ and $F(p)\ne F(q)$ imply $q\cdot F(p)>M$.

**Theorem (Freixas and Mas-Colell 1987).**

1. If Engel curves are affine, $f(p,m)=a(p)+b(p)\,m$ on $I$, then for every income distribution aggregate demand satisfies the weak axiom.
2. Conversely, under the nondegeneracy conditions of the source, if aggregate demand satisfies the weak axiom for every finite income distribution in $I$, then Engel curves are affine on $I$.
3. For a given distribution, conditions on the dispersion of Engel curves across incomes, of the increasing-spread type, imply the weak axiom in the aggregate.

## Depends on

- [Revealed preference relations and GARP](../demand-systems-and-integrability/revealed-preference-relations.md)
- [Rank of a demand system](demand-system-rank.md)

## Proof depends on

- [Revealed preference relations and GARP](../demand-systems-and-integrability/revealed-preference-relations.md)

## Expansion

- Part 1: with affine Engel curves aggregate demand equals the demand of a representative consumer with income M, which is utility-generated, so the weak axiom holds.
- Part 2: concentrate income distributions at two nearby incomes and use the aggregate quadratic-form condition to force the second income derivative of demand to vanish.
- Part 3: decompose the aggregate Jacobian into Slutsky and income-effect parts and use dispersion to sign the latter.

## Sources

- [Freixas and Mas-Colell (1987), Engel curves leading to the weak axiom in the aggregate, Econometrica 55](https://doi.org/10.2307/1913598)
