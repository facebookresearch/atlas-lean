# Baumol multiproduct natural monopoly cost tests

In a multiproduct industry, scale economies alone do not make a single firm cheapest. Baumol showed that strictly declining ray average cost, as in condition 2 below, combined with transray convexity across the relevant output hyperplane does imply that the cost function is subadditive, the defining property of natural monopoly.

**Setting.** Let $C:\mathbb{R}^m_+\to\mathbb{R}_+$ be a cost function with $C(0)=0$, and fix $y\in\mathbb{R}^m_+\setminus\{0\}$. Use the [multiproduct cost concepts](multiproduct-cost-concepts.md) of ray average cost and transray convexity.

**Theorem (Baumol 1977).** Suppose that

1. there is a hyperplane $H=\{z\ge0:a\cdot z=a\cdot y\}$ with $a\in\mathbb{R}^m_{++}$ such that $C$ is convex on $H$; and
2. on every ray ending at $z\in H$, $C(tz)/t>C(z)$ whenever $0<t<1$ and $tz\le y$ componentwise.

Then $C$ is strictly subadditive at $y$: for any nonzero $y^1,\dots,y^k\ge 0$ with $\sum_j y^j=y$, $k\ge 2$,

$$
C(y)<\sum_{j=1}^k C(y^j).
$$

## Expansion

- Set $t_j=a\cdot y^j/a\cdot y\in(0,1)$, so $\sum_j t_j=1$ and $y^j/t_j\in H$.
- Declining ray average cost gives $C(y^j)>t_j\,C(y^j/t_j)$.
- Since $y=\sum_j t_j\,(y^j/t_j)$ is a convex combination in $H$, transray convexity gives $C(y)\le\sum_j t_jC(y^j/t_j)<\sum_jC(y^j)$.

## Depends on

- [Multiproduct cost concepts](multiproduct-cost-concepts.md)

## Proof depends on

- [Multiproduct cost concepts](multiproduct-cost-concepts.md)

## Sources

- Baumol (1977), On the proper cost tests for natural monopoly in a multiproduct industry, American Economic Review 67(5), 809-822 (cited from the original journal; no verified DOI).
- Related verified record on multiproduct scale economies: Panzar and Willig (1977), Economies of scale in multi-output production, Quarterly Journal of Economics 91(3), 481-493: [doi:10.2307/1885979](https://doi.org/10.2307/1885979)
