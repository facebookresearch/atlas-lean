# Weak axiom for market excess demand

The weak axiom of revealed preference, imposed on aggregate excess demand, says that a bundle of net trades affordable at another price system is never revealed preferred back to it; individual demands satisfy it, market demand need not.

**Setting.** Let $z:\mathbb{R}^\ell_{++}\to\mathbb{R}^\ell$ be a market excess demand function, homogeneous of degree zero and satisfying Walras' law $p\cdot z(p)=0$.

**Definition (weak axiom).** The function $z$ satisfies the weak axiom if for all $p,p'\in\mathbb{R}^\ell_{++}$,

$$
z(p)\neq z(p')\ \text{ and }\ p\cdot z(p')\le 0\quad\Longrightarrow\quad p'\cdot z(p)>0 .
$$

It satisfies the strict weak axiom if, for all $p,p'$ that are not proportional, $p\cdot z(p')\le 0$ implies $p'\cdot z(p)>0$.

**Consequence.** If $z(p^*)=0$ and $z(p)\neq 0$, then $p\cdot z(p^*)=0\le 0$, so the weak axiom yields

$$
p^*\cdot z(p)>0 ,
$$

the weak axiom against an equilibrium used in stability theory.

## Depends on

- [Walras' law: exhausted budgets give excess demand of value zero](../../dot-product-excess-demand-eq-zero.md)

## Proof depends on

None.

## Sources

- [Wald, A. (1951). On Some Systems of Equations of Mathematical Economics. Econometrica 19, 368-403.](https://doi.org/10.2307/1907464)
- [Mas-Colell, A. (1977). On the equilibrium price set of an exchange economy. Journal of Mathematical Economics 4, 117-126 (shows aggregate demand need not satisfy the axiom).](https://doi.org/10.1016/0304-4068(77)90002-7)
