# Samuelson-Swamy invariance theorem

The Konüs cost-of-living index is the same at every reference utility level exactly when preferences are homothetic. Then the price index is a ratio of unit costs, the [Malmquist quantity index](economic-price-quantity-index.md) of strictly positive quantity bundles a ratio of a dual linearly homogeneous utility, and the two multiply to the expenditure ratio.

**Setting.** Let $u:\mathbb{R}^N_+\to\mathbb{R}$ be continuous, nondecreasing, quasiconcave and locally nonsatiated, with expenditure function $e$ and level set $U^\circ$ of attained levels above $u(0)$. Preferences are homothetic if $u(q)\ge u(q')$ implies $u(\lambda q)\ge u(\lambda q')$ for all $\lambda>0$.

**Theorem (Samuelson and Swamy 1974).** The following are equivalent:

1. $P_K(p^0,p^1;v)=e(v,p^1)/e(v,p^0)$ does not depend on $v\in U^\circ$, for all $p^0,p^1\in\mathbb{R}^N_{++}$;
2. $e(v,p)=c(p)\,\phi(v)$ on $U^\circ\times\mathbb{R}^N_{++}$ for some positive $c,\phi$;
3. preferences are homothetic on the upper level sets indexed by $U^\circ$.

Under these conditions, with $f$ linearly homogeneous representing the preferences and normalized so $c$ is its unit cost, $P_K=c(p^1)/c(p^0)$ and, whenever $q^t$ is optimal at $p^t$ with $p^t\cdot q^t>0$ for $t=0,1$,

$$
\frac{c(p^1)}{c(p^0)}\cdot\frac{f(q^1)}{f(q^0)}=\frac{p^1\cdot q^1}{p^0\cdot q^0}.
$$

**Proof idea.** Fixing reference values in (1) factorizes $e$ as in (2). Under the stated hypotheses each upper level set is recovered as $\{q\ge 0: p\cdot q\ge e(v,p)\ \forall p\gg 0\}$, so (2) makes the level sets radial scalings of one set. At an optimum $p^t\cdot q^t=c(p^t)f(q^t)$.

## Depends on

- [Economic price and quantity indexes](economic-price-quantity-index.md)
- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)

## Proof depends on

- [Expenditure is concave in prices](../../expenditure-function/concave-on-expenditure.md)
- [Expenditure at the indirect utility level equals wealth](../../duality-of-expenditure-and-indirect-utility/expenditure-indirect-utility-eq.md)

## Sources

- Samuelson and Swamy (1974), Invariant economic index numbers and canonical duality: survey and synthesis, American Economic Review 64, 566–593.
- [Related record: Samuelson (1974), Remembrances of Frisch, European Economic Review 5, 7–23 (a separate essay by Samuelson, not the invariance paper)](https://doi.org/10.1016/0014-2921(74)90004-x)
- [Konüs (1939), The Problem of the True Index of the Cost of Living, Econometrica 7, 10–29 (definition of the true index)](https://doi.org/10.2307/1906997)
