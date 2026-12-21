# Finite and infinite endpoint limits of Sobolev derivatives

Let $I=(a,b)$ be a nonempty real interval, with either end allowed to be infinite, and let $m\ge1$ be an integer. Use complex $H^m(I)$: $f,f',\dots,f^{(m)}$ are in $L^2(I)$ and the derivatives of orders $0$ through $m-1$ have locally absolutely continuous representatives whose almost-everywhere derivatives are the next derivatives. For every $0\le j<m$, the locally absolutely continuous representative of $f^{(j)}$ has a finite one-sided limit at each endpoint. At an infinite endpoint the limit is zero. In particular the continuous representative of $f$ is bounded on $I$. No endpoint value is asserted for its highest $L^2$ derivative.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the underlying Sobolev class is the order-$m$, exponent-two class, with real and imaginary parts taken componentwise. Here its interval description uses locally absolutely continuous representatives as in (2.120).

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): at a finite endpoint, the next derivative is integrable on the finite tail by Cauchy–Schwarz against one. At an infinite endpoint use Cauchy–Schwarz on $|f^{(j)}f^{(j+1)}|$ instead.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): use the interval fundamental theorem on real and imaginary parts. On finite tails it gives the limit of the representative as an absolutely convergent integral. For an infinite tail apply it on compact subintervals to the squared modulus.
- [Strict derivative of the squared norm](../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): write $v=f^{(j)}$. On each compact subinterval $|v|^2$ is absolutely continuous (the square norm is Lipschitz on bounded sets) with a.e. derivative $2\operatorname{Re}(\overline v\,v')$. Its derivative is integrable on the entire tail, so $|v|^2$ has a limit. A positive limit contradicts square integrability on an infinite tail, hence $v\to0$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on an infinite tail the integrands in the squared-modulus identity, truncated at the moving endpoint, are dominated by $2|v||v'|\in L^1$. Hence $|v|^2$ has a limit; square integrability forces this limit to be zero. The left endpoint uses the reversed orientation.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=107), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.7, (2.117)–(2.121) and Lemma 2.31 with its proof, p. 95.
