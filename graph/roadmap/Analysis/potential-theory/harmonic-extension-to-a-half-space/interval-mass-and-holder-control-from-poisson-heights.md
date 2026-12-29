# Interval mass and Hölder control from Poisson heights

Let $F$ be a Herglotz–Nevanlinna function with real-line representation

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac{1}{t-z}-\frac{t}{1+t^2}\right)d\mu(t),\qquad \operatorname{Im}z>0,$$

where $a\in\mathbb R$, $b\ge0$, and $\mu$ is a positive Borel measure with $\int(1+t^2)^{-1}\,d\mu(t)<\infty$. For every $x\in\mathbb R$ and every $y>0$ one has

$$\mu([x-y,x+y])\le 2y\,\operatorname{Im}F(x+iy).$$

Fix $0<\alpha\le1$. If $C(x)=\sup_{0<y\le1} y^{1-\alpha}\operatorname{Im}F(x+iy)$ is locally bounded, then $\mu$ is locally Hölder of exponent $\alpha$: on every compact interval $K$ there is $L_K<\infty$ such that $\mu((s,t])\le L_K(t-s)^\alpha$ whenever $s<t$ belong to $K$. Equivalently, the increasing function with increments $G(t)-G(s)=\mu((s,t])$ is locally $\alpha$-Hölder; it may be normalized by $G(0)=0$.

## Depends on

- [Herglotz–Nevanlinna functions on the upper half-plane](../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/herglotz-nevanlinna-functions.md): the class of functions $F$ the statement is about.
- [Real-line representing data of a Herglotz–Nevanlinna function](../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md): the data $(a,b,\mu)$ and the representation of $F$ on the upper half-plane.
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): the function is holomorphic in the open upper half-plane and has positive imaginary part there.
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the representing measure is defined on the Borel sets of the real line, in particular on closed and half-open intervals.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the two terms of the compensated complex kernel are integrated together.
- [Hölder continuity on a set](../../partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md): the Hölder constant for the cumulative mass function is allowed to depend on the compact interval.

## Proof depends on

- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): take imaginary parts. Besides $by\ge0$, the result is the integral of $y/((t-x)^2+y^2)$. This kernel is nonnegative on the line and is at least $1/(2y)$ on the entire closed interval $[x-y,x+y]$, including its endpoints.
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): integrating the resulting lower bound gives $\mu([x-y,x+y])/(2y)\le\operatorname{Im}F(x+iy)$. For $s<t$ in $K$ at distance at most two, use $x=(s+t)/2$ and $y=(t-s)/2$. Local boundedness gives $M_K=\sup_{x\in K} C(x)<\infty$, so the mass of $(s,t]$ is at most $2^{1-\alpha}M_K(t-s)^\alpha$. For distances greater than two use $\mu(K)\le 2^{-\alpha}\mu(K)(t-s)^\alpha$. The weighted mass assumption makes $\mu(K)$ finite because the weight has a positive minimum on $K$. Taking the larger constant proves the claim.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The closed-interval estimate and Hölder conclusion are posed as an exercise in Problem 3.25, printed p. 128. Theorem 3.20, (3.94)–(3.96), printed p. 121, gives the compensated representation and its imaginary part.
