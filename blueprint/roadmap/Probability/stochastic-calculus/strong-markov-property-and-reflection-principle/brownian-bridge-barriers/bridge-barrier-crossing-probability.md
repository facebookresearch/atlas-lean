# Barrier crossing probability of a Brownian bridge

A Brownian bridge from $x$ to $y$ on $[0,T]$, with both endpoints below a level $b$, reaches $b$ with probability $\exp(-2(b-x)(b-y)/T)$. The proof divides the barrier-killed transition density by the free Gaussian density.

## Statement

Fix a horizon $T>0$, a barrier level $b\in\mathbb{R}$ and endpoints $x,y\in\mathbb{R}$ with

$$
x<b, \qquad y<b.
$$

Let $(X_t)_{0\le t\le T}$ be a Brownian bridge from $x$ to $y$ on $[0,T]$ with unit variance rate. Equivalently, $X$ has the law of a standard Brownian motion $W$ started at $x$, conditioned on $W_T=y$. Here the conditional law is the continuous-in-$y$ version of the regular conditional distribution. Then

$$
P\Big(\max_{0\le t\le T} X_t \ge b\Big) = \exp\!\Big(-\frac{2(b-x)(b-y)}{T}\Big).
$$

Since the running maximum has a continuous law, the same value holds for the strict event $\{\max_{t\le T} X_t > b\}$. The survival probability is $P(\max_{t\le T} X_t < b) = 1-\exp(-2(b-x)(b-y)/T)$.

**Variance rate.** If the bridge is built from $\sigma W$ with $\sigma>0$, the crossing probability is $\exp(-2(b-x)(b-y)/(\sigma^2 T))$. In other words, replace $T$ by $\sigma^2 T$.

**Boundary cases.** If $x\ge b$ or $y\ge b$, the path starts or ends at or above $b$, so the crossing probability equals $1$. The formula gives $1$ at $x=b$ or $y=b$, so the two cases agree on the boundary. For $x,y<b$ the probability lies strictly in $(0,1)$. It tends to $1$ as $T\to\infty$ and to $0$ as $T\downarrow 0$.

## Proof sketch

Write $\varphi_T(z) = (2\pi T)^{-1/2}\exp(-z^2/(2T))$ for the free Gaussian transition density. Let $W$ be a standard Brownian motion started at $x<b$. By the killed-density result, for $y<b$,

$$
P\Big(\max_{t\le T} W_t < b,\ W_T\in dy\Big) = \big[\varphi_T(y-x) - \varphi_T(2b-x-y)\big]\,dy .
$$

The free density $P(W_T\in dy) = \varphi_T(y-x)\,dy$ is strictly positive for every $y$, so the ratio below is well defined. Disintegrating with respect to $W_T$ gives, for almost every $y<b$,

$$
P\Big(\max_{t\le T} X_t < b\Big) = 1 - \frac{\varphi_T(2b-x-y)}{\varphi_T(y-x)} = 1 - \exp\!\Big(-\frac{(2b-x-y)^2-(y-x)^2}{2T}\Big).
$$

The difference of squares factors as $(2b-x-y)^2-(y-x)^2 = (2b-2y)(2b-2x) = 4(b-x)(b-y)$. This yields the stated exponent $2(b-x)(b-y)/T$.

To pass from almost every endpoint to every $y<b$, use the same centred bridge $B$ for all endpoints: $X^y_t=x+B_t+(t/T)(y-x)$. If $z<y$, then $X^z_t\le X^y_t$ for all $t$, so the survival probability is nonincreasing in the endpoint. Approach $y$ from each side along endpoints where the identity holds; these points are dense because the endpoint density is positive. The two explicit survival probabilities have the same limit by continuity of the exponential formula, so they squeeze the desired probability. This argument does not assume the bridge maximum is atomless. For fixed endpoints the resulting formula is continuous as a function of the barrier above both endpoints, which proves the asserted equality for strict and non-strict crossing. For variance rate $\sigma^2>0$, apply the unit-rate result to the path and barrier divided by $\sigma$.

## Remarks

- A lower barrier $a<\min(x,y)$ is handled by reflecting: the probability is $\exp(-2(x-a)(y-a)/T)$.

## Depends on

- [Brownian bridge from x to y](brownian-bridge.md)

## Proof depends on

- [Brownian bridge from x to y](brownian-bridge.md)
- [Brownian density killed at a barrier](brownian-density-killed-at-a-barrier.md)

## Sources

- M. Giles, [*Module 4: Monte Carlo path simulation*, slide 34, “Barrier crossing”](https://people.maths.ox.ac.uk/gilesm/mc/module_4/module_4_1.pdf#page=34), first display: with upper barrier $B$ and both endpoints below it, the exponent is $-2(B-S_n)(B-S_{n+1})/(b^2 h)$. His $b$ is volatility, $h$ the time increment. The monotone squeeze above justifies using the continuous bridge kernel at every endpoint, not just almost every endpoint.
- P. V. Shevchenko, [“Addressing the bias in Monte Carlo pricing of multi-asset options with multiple barriers through discrete sampling,” §2.3, equations (10)–(11)](https://arxiv.org/pdf/0904.1157#page=6), *Journal of Computational Finance* 6(3) (2003), 1–20. For one asset take log-price endpoints $x,y$ and log barrier $b$. Then the two logarithmic ratios in (11) are $b-x$ and $b-y$. On that interval pinning the endpoints removes the constant drift.
