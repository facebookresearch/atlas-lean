# Laplace limit of the Erlang C integral

Fix $\beta>0$. For real $a>0$ put $s=a+\beta\sqrt a$. Then

$$
\lim_{a\to\infty}\int_0^\infty ax(1+x)^{s-1}e^{-ax}\,dx
=1+\beta\frac{\Phi(\beta)}{\varphi(\beta)},
$$

where $\varphi(v)=e^{-v^2/2}/\sqrt{2\pi}$ and $\Phi(v)=\int_{-\infty}^v\varphi(t)\,dt$. In D’Auria’s moment representation $X_a$ has density $ax(1+x)^{a-1}e^{-ax}$ on $(0,\infty)$. This is the negative derivative of $(1+x)^a e^{-ax}$, which decreases from one to zero, so the density integrates to one. Multiplying it by $(1+x)^{\beta\sqrt a}$ shows that the displayed integral is $E[(1+X_a)^{\beta\sqrt a}]$.

## Proof

Write $r=\sqrt a$ and substitute $x=u/r$. The integrand, including the Jacobian, becomes $u e^{H_r(u)}\,du$, where

$$
H_r(u)=r^2\bigl(\log(1+u/r)-u/r\bigr)+(\beta r-1)\log(1+u/r).
$$

For each fixed $u\ge0$, the second-order Taylor expansion of $\log(1+u/r)$ gives $H_r(u)\to\beta u-u^2/2$.
To control the whole half-line, use $z-\log(1+z)=\int_0^z t/(1+t)\,dt\ge z^2/(2(1+z))$ for $z\ge0$. Since $0\le\log(1+z)\le z$, this gives

$$
H_r(u)\le\beta u-\frac{u^2}{2(1+u/r)}.
$$

For $u\le r$ the right side is at most $\beta u-u^2/4$. For $u\ge r$ it is at most $(\beta-r/4)u\le-u$ once $r\ge4(\beta+1)$. Thus $u(e^{\beta u-u^2/4}+e^{-u})$ is an integrable bound independent of $r$ for all sufficiently large $r$. Dominated convergence gives the limiting integral $\int_0^\infty u e^{\beta u-u^2/2}\,du$.

To evaluate it, set $F(u)=e^{\beta u-u^2/2}$. Completing the square and substituting $v=\beta-u$ gives $\int_0^\infty F(u)\,du=\Phi(\beta)/\varphi(\beta)$. Now $uF(u)=\beta F(u)-F'(u)$, with $F(0)=1$ and $F(u)\to0$ at infinity. Integration gives the stated limit.

## Depends on

- [Standard normal CDF](../../central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, [“A lower bound for the Erlang C formula in the Halfin–Whitt regime”](https://doi.org/10.1007/s11134-011-9244-z), *Queueing Systems* 68 (2011), 361–363, p. 362, equations (3) and (5): the limiting value and the reciprocal integral.
- The same authors, [“Refining Square-Root Safety Staffing by Expanding Erlang C”](https://doi.org/10.1287/opre.1110.0991), *Operations Research* 59 (2011), 1512–1522. Equation (2.5) in the [authors’ text](https://nuhagphp.univie.ac.at/janssen/data/p166.pdf) gives the reciprocal integral for all real $s>a>0$; §2.2, Theorem 3 gives the fixed-$\beta$ expansion of $C(s,a)$ as $a\to\infty$.
- B. D’Auria, [“A short note on the monotonicity of the Erlang C formula in the Halfin–Whitt regime”](https://arxiv.org/abs/1112.3689v1), arXiv:1112.3689v1 (2011), equations (3)–(4) and the start of the proof of Theorem 1: the density and moment interpretation.
