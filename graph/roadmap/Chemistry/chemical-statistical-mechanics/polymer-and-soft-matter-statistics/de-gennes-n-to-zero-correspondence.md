# de Gennes n to 0 Correspondence for Self-Avoiding Polymers

In the $O(n)$ spin model with spins of squared length $n$, every term of the high-temperature expansion of the two-point function other than a single self-avoiding walk carries a factor vanishing at $n=0$, so the $n\to 0$ limit of the two-point function is the self-avoiding-walk generating function.

Let $G=(V,E)$ be a finite simple graph and $\beta\in\mathbb{R}$. For an integer $n\ge 1$ let the spins $S_x$, $x\in V$, be independent and uniformly distributed on the sphere of radius $\sqrt{n}$ in $\mathbb{R}^n$. Their moments are, for $k\ge 1$ and indices $a_1,\dots,a_{2k}\in\{1,\dots,n\}$,

$$
\big\langle S^{a_1}\cdots S^{a_{2k}}\big\rangle_0=\frac{n^{k-1}}{(n+2)(n+4)\cdots(n+2k-2)}\sum_{\pi}\prod_{\{r,s\}\in\pi}\delta_{a_ra_s},
$$

where $\pi$ runs over the perfect matchings of $\{1,\dots,2k\}$, and odd moments vanish. Define

$$
Z_n(\beta)=\Big\langle\prod_{\{x,y\}\in E}\big(1+\beta\,S_x\cdot S_y\big)\Big\rangle_0,\qquad
G_n(x,y;\beta)=\frac{1}{Z_n(\beta)}\Big\langle S_x^1S_y^1\prod_{\{x',y'\}\in E}\big(1+\beta\,S_{x'}\cdot S_{y'}\big)\Big\rangle_0 .
$$

Then:

1. $Z_n(\beta)$ and $Z_n(\beta)G_n(x,y;\beta)$ are polynomials in $\beta$ whose coefficients are rational functions of $n$ with poles only in $\{-2,-4,-6,\dots\}$; this defines both for all real $n>-2$, and $Z_0(\beta)=1$.

2. For all $x,y\in V$,

    $$
    \lim_{n\to 0}G_n(x,y;\beta)=\sum_{\gamma:x\to y}\beta^{|\gamma|},
    $$

    where the sum runs over self-avoiding paths $\gamma$ in $G$ from $x$ to $y$, $|\gamma|$ is the number of edges of $\gamma$, and the empty path gives $1$ when $x=y$.

3. Consequently, for $G$ a box $\Lambda\subset\mathbb{Z}^d$ containing $[-m,m]^d$, the coefficient of $\beta^m$ in $\lim_{n\to 0}\sum_{y\in\Lambda}G_n(0,y;\beta)$ equals the number $c_m$ of $m$-step self-avoiding walks on $\mathbb{Z}^d$.

## Context

de Gennes' observation identifies the statistics of long flexible polymers in good solvent with the formal $n\to 0$ limit of the $O(n)$ model, so that polymer exponents such as $\gamma$ and $\nu$ can be computed by renormalization-group methods for magnets. The exact combinatorial identity above is the rigorous core; the identification of critical exponents is a further physical step.

## Depends on

None.

## Proof depends on

None.

## Expansion

Expand the product over edges into a sum over edge subsets $A\subseteq E$ with weight $\beta^{|A|}$, and factor the expectation over vertices using independence. A vertex whose total degree (edges of $A$ plus the inserted spins at $x$ and $y$) is odd contributes zero; a vertex of total degree $2k\ge 4$ contributes the prefactor $n^{k-1}/((n+2)\cdots(n+2k-2))$, which vanishes at $n=0$, while index sums contribute only nonnegative powers of $n$. Hence at $n=0$ only subsets whose vertices all have total degree $0$ or $2$ survive: a self-avoiding path from $x$ to $y$ carrying the fixed index $1$ together with disjoint cycles, each cycle contributing a free index sum equal to $n$, which vanishes; the same argument gives $Z_0=1$. Prerequisites: the spherical moment formula (via Gaussian integration and the Gamma function), the bookkeeping of index contractions on subgraphs, and the passage from the finite-graph identity to coefficientwise statements on $\mathbb{Z}^d$.

## Sources

- P.-G. de Gennes, Exponents for the excluded volume problem as derived by the Wilson method, Phys. Lett. A 38 (1972) 339-340, [doi:10.1016/0375-9601(72)90149-1](https://doi.org/10.1016/0375-9601%2872%2990149-1)
