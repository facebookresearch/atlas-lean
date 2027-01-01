# Imaginary part of a Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$

Let $S\subset\mathbb R$ have only finitely many points in each bounded interval (it may be empty or finite), let $m_s>0$ for $s\in S$ with $\sum_{s\in S}m_s/(1+s^2)<\infty$, and let $a\in\mathbb R$ and $b\ge0$. For $s\in\mathbb R$ and $z\neq s$ write $\varphi_s(z)=\frac1{s-z}-\frac{s}{1+s^2}$. Let $F(z)=a+bz+\sum_{s\in S}m_s\varphi_s(z)$ on $\mathbb C\setminus S$, where the series converges absolutely.

**Lemma.** For $x,y\in\mathbb R$ with $x+iy\notin S$,

$$
\operatorname{Im}F(x+iy)=y\Bigl(b+\sum_{s\in S}\frac{m_s}{|s-x-iy|^2}\Bigr),
$$

and the series on the right converges. In particular $F$ is real on $\mathbb R\setminus S$, and $\operatorname{Im}F(x+iy)$ has the sign of $y$ unless $b=0$ and $S$ is empty, in which case $F=a$ is constant.

## Depends on

- [A Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$ converges locally normally off its poles and is differentiated termwise](termwise-derivative-of-a-locally-finite-herglotz-series.md), for the absolute convergence that defines $F$.

## Proof depends on

- [Tail bound for the Herglotz kernel $1/(s-z)-s/(1+s^2)$ when $|z|\le R$ and $|s|\ge2R+1$](herglotz-kernel-tail-bound.md): the bound $1/|s-z|^2\le4/(1+s^2)$ for all but finitely many $s$ shows that $\sum_{s\in S}m_s/|s-x-iy|^2$ converges, also when $y=0$.
- The identity $\operatorname{Im}\varphi_s(x+iy)=y/|s-x-iy|^2$ for real $s$, and the fact that taking imaginary parts commutes with an absolutely convergent sum.

## Expansion

- Formalize the formula.

## Sources

- Derived here.
