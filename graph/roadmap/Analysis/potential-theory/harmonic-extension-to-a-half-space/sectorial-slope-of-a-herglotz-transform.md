# The sectorial slope at infinity of a Herglotz transform

Let $F$ have upper half-plane Herglotz–Nevanlinna representation

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac1{t-z}-\frac{t}{1+t^2}\right)d\mu(t),$$

where $a$ is real, $b\ge0$, and $\mu$ is a positive Borel measure with $\int(1+t^2)^{-1}\,d\mu(t)<\infty$. Use the reflected value $F(z)=\overline{F(\bar z)}$ in the lower half-plane. Then for each $0<\delta\le1$,

$$\frac{F(z)}{z}\longrightarrow b\qquad\bigl(|z|\to\infty,\ |\operatorname{Im}z|\ge\delta|z|\bigr).$$

No finite total mass is required for this slope. If in addition $\int |t|\,d\mu(t)<\infty$, then $F(z)-bz\to\widetilde a$ in the same sectors, with real intercept $\widetilde a=a-\int t/(1+t^2)\,d\mu(t)$.

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md): the representation $(a,b,\mu)$ in the display.
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): the represented function is holomorphic in the open upper half-plane; the display also allows real constants ($b=0$, $\mu=0$).
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the measure on the real axis need only have finite weighted mass.

## Proof depends on

- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): use the finite measure $d\nu(t)=d\mu(t)/(1+t^2)$. The two terms of the compensated integral must be combined before integration: the resulting kernel against $\nu$ is $(1+tz)/(t-z)$. For $z=x+iy$ with $y\ne0$, one has $|t-z|\ge |y|$ and $|y|\,|t|\le |z|\,|t-z|$, the latter because the difference of the squared right and left sides is $(xt-|z|^2)^2$. Thus $|(1+tz)/(t-z)|\le(1+|z|^2)/|y|$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): after division by $z$ the kernel tends to zero for each fixed $t$. In the stated sectors, for $|z|\ge1$, its modulus is at most $2/\delta$, integrable against $\nu$. Apply dominated convergence along any sequence tending to infinity in the sectors to get the slope. Under the first-moment assumption, $\mu([-1,1])$ is finite by the weighted bound and $\mu(\{|t|>1\})\le\int |t|\,d\mu$. Thus the compensator may be integrated separately. The remaining term $\int(t-z)^{-1}\,d\mu(t)$ has modulus at most $\mu(\mathbb R)/|y|$ and tends to zero. The real coefficients and real measure give the reflected expression in the lower half-plane as well.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The slope and intercept limits are posed as an exercise in Problem 3.24, printed p. 128. See Theorem 3.20, (3.94)–(3.96), p. 121, for the representation and reflection, Corollary 3.21, (3.99), p. 122, for the intercept $\widetilde a$, and Problem 3.23, (3.114)–(3.115), p. 127, for the weighted kernel estimate.
