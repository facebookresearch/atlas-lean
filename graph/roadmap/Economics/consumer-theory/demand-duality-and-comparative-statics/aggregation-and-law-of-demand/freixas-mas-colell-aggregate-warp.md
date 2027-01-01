# Freixas-Mas-Colell aggregate weak axiom

Aggregate demand of households with a common demand function satisfies the weak axiom for every income distribution when Engel curves are affine, and more generally when each of them lies in a plane through the origin and has uniform curvature. For a given distribution a condition of increasing spread is enough.

**Setting.** All households share a $C^1$, unique-maximizer Marshallian demand $f(p,m)$, $p\in\mathbb{R}^n_{++}$, $m$ in an open interval $I\subseteq(0,\infty)$. For incomes $m^1,\dots,m^H\in I$ fixed independently of prices, aggregate demand $F(p)=\sum_hf(p,m^h)$ satisfies $p\cdot F(p)=M=\sum_hm^h$. It satisfies the weak axiom at fixed total income if $p\cdot F(q)\le M$ and $F(p)\ne F(q)$ imply $q\cdot F(p)>M$.

**Theorem (Freixas and Mas-Colell 1987).**

1. (Affine case.) If Engel curves are affine, $f(p,m)=a(p)+b(p)\,m$ on $I$, then for every income distribution aggregate demand satisfies the weak axiom.
2. (No torsion and uniform curvature.) For a given range of incomes the source characterizes the class of Engel curves with the following property: if all households have the same preferences, these preferences generate Engel curves in the class, and the income distribution does not depend on prices, then aggregate demand satisfies the weak axiom. The class is given by two conditions: in the relevant range the Engel curve lies in a plane through the origin, and it is either convex or concave to the origin.
3. (Given distributions; derived here.) Let $S(p,m)$ be the Slutsky matrix of $f$, and assume $v^{\top}S(p,m^h)v<0$ for all $p$, all $h$ and all $v$ not proportional to $p$. If for every $p$ and every $v$ with $v\cdot F(p)=0$ the spread $\sum_h\bigl(v\cdot f(p,m^h+t)\bigr)^2$ has a nonnegative derivative in $t$ at $t=0$, then aggregate demand satisfies the weak axiom.

## Depends on

- [Revealed preference relations and GARP](../demand-systems-and-integrability/revealed-preference-relations.md)
- [Rank of a demand system](demand-system-rank.md)

## Proof depends on

- [Revealed preference relations and GARP](../demand-systems-and-integrability/revealed-preference-relations.md)

## Expansion

- Part 1: with affine Engel curves $F(p)=H\,f(p,M/H)$, which is $H$ times demand at mean income and need not equal $f(p,M)$. If $u$ generates $f$, then $X\mapsto u(X/H)$ makes $F(p)$ the unique optimum at income $M$, so the weak axiom holds.
- Local form for parts 2 and 3: decompose the aggregate Jacobian into Slutsky and income-effect parts. For $v\cdot F(p)=0$,

    $$
    v^{\top}DF(p)v=\sum_hv^{\top}S(p,m^h)v-\sum_h\bigl(v\cdot f_m(p,m^h)\bigr)\bigl(v\cdot f(p,m^h)\bigr).
    $$

    If this is negative for all such $v\ne0$, the weak axiom follows: for $p\ne q$ the function $g(t)=(q-p)\cdot F(p+t(q-p))$ is then strictly decreasing at each of its zeros in $[0,1]$, while a violation of the axiom would mean $g(0)\le0\le g(1)$.
- Part 2: write the Engel curve in its plane as $f(p,m)=m\,e_1+\beta(m)\,e_2$ with $p\cdot e_1=1$ and $p\cdot e_2=0$. For $v\cdot F(p)=0$ the sum of the income effects is $(v\cdot e_2)^2\sum_h\beta'(m^h)\bigl(\beta(m^h)-\lambda m^h\bigr)$ with $\lambda=\sum_h\beta(m^h)/M$. By Chebyshev's sum inequality it is nonnegative if $\beta'(m)$ and $\beta(m)/m$ are both nondecreasing or both nonincreasing on $I$. If the incomes range from $0$ on and $\beta(0)=0$, it is enough that $\beta$ is convex or concave, so Engel curves need not be affine. With the strict Slutsky condition of part 3 the local form holds. The source's own proof and the converse half of its characterization remain to be worked out.
- Part 3: the sum of the income effects is half the derivative of the spread at $t=0$, so the dispersion condition signs it. Compare the average income effect matrix in [Hildenbrand's increasing dispersion theorem](hildenbrand-increasing-dispersion.md).

## Sources

- [Freixas and Mas-Colell (1987), Engel curves leading to the weak axiom in the aggregate, Econometrica 55](https://doi.org/10.2307/1913598): abstract, for the class of Engel curves in part 2. Part 3 is derived here.
