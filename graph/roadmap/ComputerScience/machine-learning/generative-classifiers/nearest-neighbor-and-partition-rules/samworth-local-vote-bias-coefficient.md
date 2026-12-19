# Samworth's local vote-bias coefficient

**Definition (Samworth, Section 2, (2.2)).** In dimension $d\ge 1$, assume Samworth's conditions (A.1)–(A.4). Use the same fixed norm $\|\cdot\|$ on $\mathbb R^d$ for neighbour ordering and for the balls in (A.3); as there, its unit ball has zero mixed second moments. Otherwise mixed second derivatives of $\eta$ and cross-products of first derivatives of $\eta$ and $\bar f$ can contribute to the coefficient. Let $B=\{v\in\mathbb R^d:\|v\|\le 1\}$ be its closed unit ball, let $a_d$ be the Lebesgue volume of $B$ as in (A.3), and set $c_{j,d}=\int_B v_j^2\,dv$ for $1\le j\le d$, with Lebesgue integration. Let $f_1,f_2$ be the class-conditional densities on the neighborhood $U_0$ of the Bayes boundary, let $\pi=\mathbb P(Y=1)$, and put $\bar f=\pi f_1+(1-\pi)f_2$ and $\eta(x)=\mathbb P(Y=1\mid X=x)$. For $x\in U_0$ with $\bar f(x)>0$, the local vote-bias coefficient is

$$
a(x)=\frac{\displaystyle\sum_{j=1}^d c_{j,d}\left[\partial_j\eta(x)\,\partial_j\bar f(x)+\tfrac12\partial_{jj}\eta(x)\,\bar f(x)\right]}{a_d^{1+2/d}\bar f(x)^{1+2/d}},
$$

where $\partial_j$ denotes differentiation in coordinate $j$ and $\partial_{jj}$ is the second derivative in that coordinate.

## Depends on

- [Samworth's regularity conditions for nearest neighbour regret](samworth-nearest-neighbour-regularity-conditions.md)

## Sources

- R. J. Samworth, *Optimal weighted nearest neighbour classifiers*, Annals of Statistics 40(5) (2012), Section 2, norm and ball conventions and condition (A.3), p. 2738; equation (2.2), p. 2740. <https://doi.org/10.1214/12-AOS1049>
