# Weighted Stieltjes inversion on half-lines and the whole line

Let $F$ have Herglotz–Nevanlinna representing data on the open upper half-plane: for real $a$, $b\ge0$ and a positive Borel measure $\mu$ on $\mathbb R$ with $\int(1+s^2)^{-1}\,d\mu(s)<\infty$,

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac1{s-z}-\frac{s}{1+s^2}\right)d\mu(s).$$

Let $J$ be an open half-line or all of $\mathbb R$, and $f:\overline J\to\mathbb C$ be continuous. Suppose either $|f(x)|\le C/(1+x^2)$ or $b=0$, $\mu(\mathbb R)<\infty$ and $f$ is bounded. Then

$$\lim_{y\downarrow0}\frac1\pi\int_J f(x)\operatorname{Im}F(x+iy)\,dx=\int_J f\,d\mu+\frac12\sum_{c\in\partial J}f(c)\mu(\{c\}).$$

The boundary is taken in $\mathbb R$: there is one term on a half-line and none on the whole line.

## Depends on

- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): the parameter $z$ is in the open upper half-plane. Real constant functions are permitted by the displayed representation.
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the representing measure is on the Borel sets of the real line.

## Proof depends on

- [Green's function and Poisson kernel of a half-space](../green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-half-space.md): taking imaginary parts gives $\pi^{-1}\operatorname{Im}F(x+iy)=by/\pi+\int P_y(x-s)\,d\mu(s)$, where $P_y(v)=y/[\pi(v^2+y^2)]$. The drift contributes zero in the limit: in the first case $f$ is integrable, and in the second $b=0$.
- [Arctangent integral](../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/integral-div-add-sq.md): the arctangent primitive shows $P_y$ is even, has mass one, and has mass tending to zero outside each fixed neighborhood of zero. Write $A_y(s)=\int_J P_y(x-s)f(x)\,dx$. At each interior point, continuity and the shrinking tail bound give $A_y(s)\to f(s)$; outside $\overline J$ the limit is zero. At a finite endpoint $c$ the integration takes exactly one half of the even kernel. Subtract $f(c)$ on that side and use continuity there to obtain $A_y(c)\to f(c)/2$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): in the finite-mass case, $\int_J P_y(x-s)|f(x)|\,dx\le\|f\|_\infty$. In the weighted case this integral is at most $K/(1+s^2)$ uniformly for $0<y\le1$: for $|s|\ge2$ split at $|x|=|s|/2$. On the outer part use $|f(x)|\le4C/(1+s^2)$ and unit kernel mass. On the inner part $P_y(x-s)\le4/(\pi s^2)$ and $\int_J |f|\le\pi C$. For $|s|<2$ the unit mass bound suffices. In either case the majorant is integrable against $\mu$, which is locally finite and thus sigma-finite. This justifies the interchange giving $\int A_y\,d\mu$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): apply dominated convergence against $\mu$ using the same majorant and the three pointwise limits. No atom or boundary term is assigned to infinity.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=141), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The extension to infinite endpoints is posed as an exercise in Problem 3.31, printed p. 129, referring to Corollary 3.24, (3.106)–(3.107), pp. 124–125, and the representation (3.94), p. 121.
