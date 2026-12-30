# A Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$ tends to $+\infty$ left of each pole and to $-\infty$ right of it

Let $S\subset\mathbb R$ have only finitely many points in each bounded interval (it may be empty or finite), let $m_s>0$ for $s\in S$ with $\sum_{s\in S}m_s/(1+s^2)<\infty$, and let $a\in\mathbb R$ and $b\ge0$. For $s\in\mathbb R$ and $z\neq s$ write $\varphi_s(z)=\frac1{s-z}-\frac{s}{1+s^2}$. Let $F(z)=a+bz+\sum_{s\in S}m_s\varphi_s(z)$ on $\mathbb C\setminus S$, where the series converges absolutely; $F$ is real on $\mathbb R\setminus S$.

**Lemma.** For every $s_0\in S$, as $x$ tends to $s_0$ through real numbers,

$$
\lim_{x\to s_0^-}F(x)=+\infty,\qquad\lim_{x\to s_0^+}F(x)=-\infty .
$$

Moreover, near $s_0$ one has $F(z)=-m_{s_0}/(z-s_0)+g(z)$ with $g$ complex differentiable on a disc about $s_0$; in particular $(z-s_0)F(z)\to-m_{s_0}\neq0$ as $z\to s_0$ with $z\neq s_0$.

## Depends on

- [A Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$ converges locally normally off its poles and is differentiated termwise](termwise-derivative-of-a-locally-finite-herglotz-series.md), for the definition of $F$.

## Proof depends on

- [A Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$ converges locally normally off its poles and is differentiated termwise](termwise-derivative-of-a-locally-finite-herglotz-series.md), applied to $S\setminus\{s_0\}$, for complex differentiability of the remaining sum near $s_0$.
- [A function with a derivative at a point is continuous there](../../../calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md), for continuity of that remainder at $s_0$.
- [Imaginary part of a Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$](imaginary-part-of-a-locally-finite-herglotz-series.md), for the reality of $F$ on $\mathbb R\setminus S$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
