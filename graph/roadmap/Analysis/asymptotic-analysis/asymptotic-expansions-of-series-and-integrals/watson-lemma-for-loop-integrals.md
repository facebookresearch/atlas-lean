# Watson's lemma for loop integrals

Let $\delta>0$, and let $g$ be a complex function on $\{v\in\mathbb C:|v|<2\delta\}\cup[0,\infty)$ that is holomorphic on the disc, with the Taylor series $g(v)=\sum_{k\ge0}c_kv^k$ there, and continuous on $[0,\infty)$. Suppose that $|g(x)|\le Ae^{Ax}$ for some $A>0$ and all $x\ge0$.

For $0<\varepsilon<2\delta$ let $\mathcal C_\varepsilon$ be the path around $[0,\infty)$ and $(-v)^{-s}$ the power on it as in [Hankel's loop integral](../../special-functions/gamma-function/hankel-loop-integral-for-the-reciprocal-gamma-function.md): the path comes from $+\infty$ on the upper side, runs counterclockwise around the circle $|v|=\varepsilon$ and returns to $+\infty$ on the lower side. For $s\in\mathbb C$ and $R>A$ the integral

$$
I(R)=\int_{\mathcal C_\varepsilon}e^{-Rv}(-v)^{-s}g(v)\,dv
$$

does not depend on $\varepsilon$, and for every integer $N\ge1$, as $R\to+\infty$,

$$
I(R)=-2\pi i\sum_{k=0}^{N-1}\frac{(-1)^kc_k}{\Gamma(s-k)}\,R^{s-1-k}+O\bigl(R^{\operatorname{Re}s-1-N}\bigr).
$$

Here $1/\Gamma$ is $0$ at the poles of $\Gamma$.

## Depends on

- [Hankel's loop integral for the reciprocal gamma function](../../special-functions/gamma-function/hankel-loop-integral-for-the-reciprocal-gamma-function.md), for the path and the power

## Proof depends on

- [Hankel's loop integral for the reciprocal gamma function](../../special-functions/gamma-function/hankel-loop-integral-for-the-reciprocal-gamma-function.md)
- [Cauchy's theorem for cycles](../../complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/sum-curve-integral-eq-zero.md), for the independence of $\varepsilon$
- [Taylor series of a holomorphic function on an open disc](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md), for the bound of the remainder near $0$

## Related topics

- [Watson's lemma for Laplace integrals](watson-laplace-integral-asymptotic.md): integrals over the half-line itself

## Expansion

First compare the statement with a published form. The proof integrates the Taylor polynomial of $g$ term by term and bounds the remainder on the path with $\varepsilon=1/R$.

## Sources

- F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 4, for Watson's lemma and its form for loop integrals (not read; unverified).

The statement in this form and its proof are derived here.
