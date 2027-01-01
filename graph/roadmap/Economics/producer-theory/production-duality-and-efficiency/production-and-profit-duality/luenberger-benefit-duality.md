# Luenberger benefit function duality

The benefit function measures how many units of a reference bundle a consumer would give up to reach a utility level. It is translation invariant in that bundle and is conjugate dual to the expenditure function, so either one recovers the other.

**Setting.** Let $u:\mathbb{R}^n_+\to\mathbb{R}$ be continuous, nondecreasing and quasiconcave, with upper level sets $U(\bar u)=\{x:u(x)\ge\bar u\}$ nonempty. Fix a reference bundle $g\in\mathbb{R}^n_+$ with $g\neq 0$. The benefit function is

$$
b(\bar u,x;g)=\sup\{\beta\in\mathbb{R}:x-\beta g\in U(\bar u)\},
$$

and the expenditure function is $e(p,\bar u)=\inf\{p\cdot z:z\in U(\bar u)\}$ for $p\in\mathbb{R}^n_+$.

**Theorem (Luenberger 1992).** For $x$ with $b(\bar u,x;g)$ finite:

1. Translation: $b(\bar u,x+\alpha g;g)=b(\bar u,x;g)+\alpha$ for all real $\alpha$; $b$ is concave and nondecreasing in $x$.
2. Duality: with prices normalized by $p\cdot g=1$,

    $$
    b(\bar u,x;g)=\inf\{p\cdot x-e(p,\bar u):p\ge 0,\ p\cdot g=1\},
    $$

    $$
    e(p,\bar u)=\inf\{p\cdot x-b(\bar u,x;g):x\in\mathbb{R}^n_+\}.
    $$

## Expansion

- Translation and monotonicity follow directly from the definition and free disposal of upper level sets.
- Concavity follows from convexity of $U(\bar u)$.
- For the first duality formula, $x-bg\in U(\bar u)$ gives $p\cdot x-e\ge b$ under $p\cdot g=1$. For the reverse, take $\varepsilon>0$, separate $x-(b+\varepsilon)g$ strictly from $U(\bar u)$ by a nonnegative price, normalize it and let $\varepsilon\downarrow0$. The infimum need not be attained: for $u(a,b)=a+\sqrt b$, $x=(1,0)$, $\bar u=1$ and $g=(1,0)$ the only supporting price at $x$ has $p\cdot g=0$, and the infimum is approached as $p_2\to\infty$.
- The second formula follows by evaluating the inequality along a sequence in $U(\bar u)$, where $b\ge0$, whose cost tends to $e(p,\bar u)$.

## Depends on

- [Directional technology distance function](directional-distance-function.md)
- [Least cost of reaching a target utility](../../../consumer-theory/expenditure-function/expenditure.md)

## Proof depends on

- [Expenditure is concave in prices](../../../consumer-theory/expenditure-function/concave-on-expenditure.md)

## Sources

- Luenberger (1992), Benefit functions and duality, Journal of Mathematical Economics 21(5), 461-481: [doi:10.1016/0304-4068(92)90035-6](https://doi.org/10.1016/0304-4068(92)90035-6)
