# Mean-zero range of the Dirichlet derivative

Use Lebesgue measure on $(0,\pi)$ and the complex space $L^2=L^2((0,\pi);\mathbb C)$ with inner product

$$\langle g,h\rangle=\int_0^\pi\overline{g(t)}h(t)\,dt.$$

Here $H^1_0(0,\pi)$ consists of the classes $f\in L^2$ admitting an absolutely continuous representative $F:[0,\pi]\to\mathbb C$ with $F(0)=F(\pi)=0$ and square-integrable derivative. The endpoint conditions refer to $F$, not to arbitrary representatives. No endpoint derivatives are prescribed.

For $f\in H^1_0(0,\pi)$ let $Df=[F']\in L^2$ be the class of the almost-everywhere derivative of $F$ with respect to the real variable. Then $D$ is a bijection from $H^1_0(0,\pi)$ onto the subspace

$$\left\{h\in L^2:\int_0^\pi h(t)\,dt=0\right\}=\{1\}^{\perp},$$

where $1$ denotes the class of the constant function one. For each $h$ in this subspace, $D^{-1}h$ is the class of the left primitive $P_{0,h}(x)=\int_0^x h(t)\,dt$ on $[0,\pi]$. Integrals of classes use any measurable representatives.

## Depends on

- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Orthogonal complement in a Hilbert space](../../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Complex primitives with prescribed endpoints](complex-primitives-with-prescribed-endpoints.md)

## Proof depends on

- [Lebesgue measure of an open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md)
- [$L^q\subseteq L^p$ for finite measures and $p\le q$](../../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Continuous linear maps commute with interval integrals](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Absolute continuity implies continuity on the interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolute-continuity-implies-continuity.md)
- [Complex primitives with prescribed endpoints](complex-primitives-with-prescribed-endpoints.md): uniqueness and the right endpoint criterion.
- [Sharp pointwise bound for a mean-zero primitive](sharp-pointwise-bound-for-a-mean-zero-primitive.md)

## Expansion

Check the endpoint convention against the cited interval example. Two absolutely continuous representatives of the same class agree everywhere: a discrepancy, even at an endpoint, would persist on an interior interval of positive measure. Apply uniqueness of the primitive with value zero at the left end to recover each such representative from its derivative. Conversely the pointwise estimate gives a bounded primitive for every mean-zero $h$ in $L^2$, so continuity and finite interval length put the primitive itself in $L^2$. Its right endpoint is zero by the mean condition. In the inner product convention above, $\langle 1,h\rangle=\int_0^\pi h$ and $\langle h,1\rangle$ is its conjugate.

## Sources

- The range identity and inverse formula are derived here.
- For the form-domain and endpoint conventions only: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=91), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.3, interval example, (2.55), p. 78, and the text immediately after (2.58), p. 79 (not read; unverified).
