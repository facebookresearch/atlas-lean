# A Dirichlet supremum estimate gives square-integrable potentials relative bound zero

On $L^2(0,1)$ let $A$ be the Dirichlet Laplacian: $Af=-f''$ with $D(A)=\{f\in H^2(0,1): f(0)=f(1)=0\}$. For every $\varepsilon>0$ and every $f\in D(A)$, the continuous representative satisfies

$$\|f\|_\infty^2\le \frac{\varepsilon}{2}\|f''\|_2^2+\frac{1}{2\varepsilon}\|f\|_2^2.$$

Consequently, for $q\in L^2(0,1)$, multiplication $M_qf=qf$ has relative **operator** bound zero with respect to $A$. That is, $D(A)\subseteq D(M_q)=\{f\in L^2:qf\in L^2\}$ and for every $\delta>0$ there is a finite $b_\delta$ such that $\|qf\|_2\le\delta\|Af\|_2+b_\delta\|f\|_2$ on $D(A)$. The coefficient of $\|Af\|_2$ can be arbitrarily small; it is not asserted that it can be set to zero.

## Depends on

- [Completeness of Sobolev spaces on open domains](../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): here $H^2=W^{2,2}$ on the interval. In one dimension $f$ and $f^\prime$ have absolutely continuous representatives on the closed unit interval, and $f^{\prime\prime}$ is their square-integrable weak second derivative.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md): the Dirichlet conditions are zero value traces at both ends, not restrictions on $f^\prime$. Apply the interval representative description to the real and imaginary parts.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): all integral norms are with respect to Lebesgue measure; no essential bound is required on the multiplier.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): from the left trace, $f(x)=\int_0^x f^\prime(t)\,dt$. Thus $|f(x)|^2\le x\int_0^x|f^\prime(t)|^2\,dt\le\|f^\prime\|_2^2$. Using both traces in integration by parts gives $\|f^\prime\|_2^2=-\operatorname{Re}\int_0^1\overline{f} f^{\prime\prime}$; this follows by integrating the derivative of $\overline f f^\prime$.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the last integral has modulus at most $\|f\|_2\|f^{\prime\prime}\|_2$. Apply $2ab\le a^2+b^2$ with $a=\sqrt{\varepsilon}\|f^{\prime\prime}\|_2$ and $b=\|f\|_2/\sqrt{\varepsilon}$ to obtain the supremum estimate. Also $\|qf\|_2\le\|q\|_2\|f\|_\infty$. After taking the square root of the estimate and using $\sqrt{a+b}\le\sqrt a+\sqrt b$, choose $\varepsilon=2\delta^2/\|q\|_2^2$ for $q\ne0$. The coefficient of $\|Af\|_2$ is then $\delta$. For $q=0$ the estimate is immediate.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Problem 6.2, printed p. 160. The tunable supremum estimate and the zero relative bound of the potential are posed as an exercise in Problem 6.2. Relative operator boundedness and the infimum defining its bound are given in (6.1), p. 157; the interval Sobolev convention is (2.120)–(2.122), pp. 95–96.
