# A logarithmic tail test for the imaginary-axis Poisson integral

Let $F$ be a Herglotz–Nevanlinna function on the upper half-plane whose representing positive Borel measure $\mu$ satisfies $\int_{\mathbb R}(1+t^2)^{-1}d\mu(t)<\infty$. Assume that the linear coefficient in its representation is zero: for a real $a$,

$$F(z)=a+\int_{\mathbb R}\left(\frac{1}{t-z}-\frac{t}{1+t^2}\right)d\mu(t).$$

At the endpoint exponent two, the imaginary-axis growth condition is equivalent to a logarithmically weighted tail condition:

$$\int_1^\infty\frac{\operatorname{Im}F(iy)}{y^2}\,dy<\infty\quad\Longleftrightarrow\quad\int_{\mathbb R}\frac{\log(1+t^2)}{1+t^2}\,d\mu(t)<\infty.$$

The measure need not have finite total mass.

## Depends on

- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the representing measure is defined on the Borel sets of the line.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the real compensator and the Cauchy kernel in the representation are integrated together.
- [Herglotz–Nevanlinna functions on the upper half-plane](../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/herglotz-nevanlinna-functions.md)
- [Real-line representing data of a Herglotz–Nevanlinna function](../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md): the hypothesis is that the linear coefficient $b$ of the representing data is zero.
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): a Herglotz–Nevanlinna function is holomorphic with positive imaginary part in the open upper half-plane.

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): taking imaginary parts leaves the Poisson integral $\operatorname{Im}F(iy)=\int y/(t^2+y^2)\,d\mu(t)$. The weighted mass hypothesis implies $\mu([-R,R])<\infty$ for every $R$, hence sigma finiteness. Tonelli interchanges the nonnegative integrals, even if infinite: the left integral equals $\int h(t)\,d\mu(t)$ with $h(t)=\int_1^\infty [y(t^2+y^2)]^{-1}\,dy$.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for $t\ne0$ an antiderivative in $y$ is $-\log(1+t^2/y^2)/(2t^2)$, giving $h(t)=\log(1+t^2)/(2t^2)$. At $t=0$, direct integration gives $h(0)=1/2$. On $|t|\le1$ both weights are bounded and the measure is finite. On $|t|\ge1$ the ratio of $h(t)$ to $\log(1+t^2)/(1+t^2)$ is $(1+t^2)/(2t^2)$, between $1/2$ and $1$. Thus finiteness is equivalent, without identifying the two weights at an atom at zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=142), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The endpoint is posed as an exercise in Problem 3.37, printed p. 130, continuing Lemma 3.30, (3.113), p. 127, with its zero linear coefficient assumption. The compensated representation and the formula for its imaginary part are Theorem 3.20, (3.94)–(3.96), p. 121.
