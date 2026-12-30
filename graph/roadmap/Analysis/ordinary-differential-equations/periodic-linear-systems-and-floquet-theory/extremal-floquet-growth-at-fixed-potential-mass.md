# Extremal Floquet growth at fixed potential mass

Let $q$ be a nonnegative real $L$-periodic locally integrable potential with fixed mass $M=\int_0^L q(x)\,dx>0$, where $L>0$. Solutions of $y''=q y$ are taken with $y$ and $y'$ locally absolutely continuous and the equation holding almost everywhere; this extends the monodromy matrix from continuous to integrable coefficients. Let $A_q$ advance the Cauchy data $(y,y')$ of $y''=q y$ through one period, that is, map $(y(0),y'(0))$ to $(y(L),y'(L))$. Write $D(q)=\operatorname{tr}A_q$ for the **full trace** and $\gamma(q)=L^{-1}\log\rho(A_q)$ for the growing Floquet exponent per unit length, where $\rho(A_q)$ is the spectral radius. Its exact range over these potentials, for fixed $L$ and $M$, is

$$\left(\frac{1}{L}\operatorname{arcosh}(1+LM/2),\ \sqrt{M/L}\right].$$

Only the constant potential $q=M/L$ almost everywhere attains the upper endpoint; the lower endpoint is an infimum, not attained by any such integrable density. The following estimates describe how sequences approach both ends. On the length-$L$ circle $\mathbb R/L\mathbb Z$ put $d(x,y)=\min_{k\in\mathbb Z}|x-y+kL|$, let $\mu$ be the measure $d\mu=q\,dx$ on the circle, and

$$I(\mu)=\int\!\int d(x,y)(L-d(x,y))\,d\mu(x)\,d\mu(y).$$

Then

$$\frac{I(\mu)}2\ \le\ D(q)-(2+LM)\ \le\ \frac{e^{LM}-1-LM}{(LM)^2}\,I(\mu).$$

Weak convergence of finite measures on the circle means convergence of the integrals of every continuous function on the circle. A sequence $(q_n)$ of such potentials, with the same $L$ and $M$, is minimizing, that is, $\gamma(q_n)$ tends to the lower endpoint, if and only if there exist centers $a_n\in\mathbb R$ such that the translated measures $q_n(x+a_n)dx$ converge weakly to $M\delta_0$ on the circle. It is maximizing, that is, $\gamma(q_n)\to\sqrt{M/L}$, if and only if $q_n(x)dx$ converges weakly to $(M/L)dx$, with no translation needed. No uniform height bound is imposed. At the upper end one has the exact defect identity

$$\frac{M}{L}-\gamma(q)^2=\frac1L\int_0^L |p(x)-\gamma(q)|^2\,dx,$$

where $p=y'/y$ for a strictly positive solution $y$ of $y''=qy$ with $y(x+L)=e^{L\gamma(q)}y(x)$ for every real $x$; such a solution exists and is unique up to a positive factor. The shape criteria refer to weak convergence of **measures**, not $L^1$ convergence of the densities.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)

## Proof depends on

- [Sturm–Liouville initial data at an interior point](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/initial-data-at-an-interior-point.md), for the locally absolutely continuous solutions of $y''=qy$ that define $A_q$.
- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/periodic-schrodinger-floquet-monodromy.md), with $a=L$, $E=0$, $V=q$ and $\hbar^2/(2m)=1$, for $\det A_q=1$ and the trace $D(q)$.
- [One-dimensional Bloch–Floquet theorem and band criterion](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/bloch-floquet-theorem-one-dimensional.md), for the distinct real reciprocal eigenvalues when the trace exceeds $2$.
- [For a nonnegative periodic locally integrable potential, the trace of the monodromy of $y''=qy$ is $2$ plus the series of integrals of products of circle arc lengths](arc-length-series-for-the-trace-of-the-monodromy.md), for the trace series over products of arc lengths.
- [The product of the circle arcs cut out by $k\ge2$ points is at most $L^{k-2}$ times the two-point arc product of any pair of them](pairwise-domination-of-circle-arc-products.md), for the pairwise bound on the arc products and its integrated form.
- [For a nonnegative periodic locally integrable potential with monodromy trace above two, $y''=qy$ has a positive Floquet solution whose logarithmic derivative is a periodic solution of the Riccati equation](positive-floquet-solution-and-its-riccati-equation.md), for the positive Floquet solution and its Riccati equation.
- [At fixed period and positive mass, the trace of the monodromy of $y''=qy$ is continuous under weak convergence of the potential measures on the circle](weak-continuity-of-the-monodromy-trace-at-fixed-mass.md), for the continuity of the trace under weak convergence.
- [A finite measure on a circle with small two-point arc energy puts almost all of its mass near one point](concentration-of-a-circle-measure-with-small-arc-energy.md), for concentration of a measure with small arc energy.
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), for the intermediate values of $\gamma$.
- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md), for the uniform continuity of a continuous function on the circle.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md), for periodic integration by parts, applied to the product of a periodic continuously differentiable function with an absolutely continuous one.
- A product of two absolutely continuous functions on a compact interval is absolutely continuous, with the product rule almost everywhere (plain text).
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md), for the sum $\sum_{k\ge2}x^{k-2}/k!=(e^x-1-x)/x^2$ with $x=LM>0$.
- $\operatorname{arcosh}$ is continuous and strictly increasing on $[1,\infty)$, being the inverse of $\cosh$ on $[0,\infty)$ (plain text).
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for the inequality $|\langle f,g\rangle|\le\|f\|\|g\|$ in $L^2(0,L)$.
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md), rescaled to length $L$, for uniform approximation of continuous functions by trigonometric polynomials.

## Expansion

- Settle the five lemma pages linked under `## Proof depends on`, then formalize the statement.
- Check the setting against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §9.1, Theorem 9.1, printed pp. 218–219.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.1, Theorem 9.1, printed pp. 218–219, for the setting: Sturm–Liouville equations with locally integrable coefficients and locally absolutely continuous solutions. The main result is derived here.
