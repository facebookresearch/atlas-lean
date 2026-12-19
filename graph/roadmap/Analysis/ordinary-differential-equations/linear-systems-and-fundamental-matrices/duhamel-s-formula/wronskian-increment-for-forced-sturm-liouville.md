# Wronskian increment for a forced Sturm–Liouville equation

**Lemma (Teschl, §9.1, p. 218, (9.4)–(9.5), specialized to one homogeneous solution).** Let $I\subseteq\mathbb R$ be an open interval and let $p,q,r:I\to\mathbb R$ be measurable, with $1/p,q,r\in L^1_{\mathrm{loc}}(I)$ and $p,r>0$ almost everywhere. Let $u,f:I\to\mathbb C$ be absolutely continuous on every compact subinterval of $I$. For each $v=u,f$, assume there exists a locally absolutely continuous function $v^{[1]}:I\to\mathbb C$ satisfying $v^{[1]}=pv'$ almost everywhere. Use this unique continuous representative as the pointwise quasiderivative, and define $\tau v=r^{-1}(-(v^{[1]})'+qv)$ almost everywhere.

Let $z\in\mathbb C$ and let $g:I\to\mathbb C$ satisfy $rg\in L^1_{\mathrm{loc}}(I)$. Suppose $(\tau-z)u=0$ and $(\tau-z)f=g$ almost everywhere. Set $W_x(u,f)=u(x)f^{[1]}(x)-u^{[1]}(x)f(x)$. Then for every $c,x\in I$,

$$W_x(u,f)-W_c(u,f)=-\int_c^x u(t)g(t)r(t)\,dt.$$

The Wronskian is absolutely continuous on the compact interval between $c$ and $x$: its factors are bounded there, so each product increment is bounded by a fixed linear combination of the absolute increments of its factors. In the product rule for $x\mapsto W_x(u,f)$, the terms $u'f^{[1]}$ and $-u^{[1]}f'$ cancel almost everywhere because $f^{[1]}=pf'$ and $u^{[1]}=pu'$. The two equations give $(u^{[1]})'=(q-zr)u$ and $(f^{[1]})'=(q-zr)f-rg$ almost everywhere. Hence the remaining derivative is

$$u(f^{[1]})'-(u^{[1]})'f=u\bigl((q-zr)f-rg\bigr)-(q-zr)uf=-ugr.$$

Integrate this derivative from $c$ to $x$ by the fundamental theorem of calculus for absolutely continuous functions. The integral is oriented, so the formula also holds when $x<c$.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): use absolute continuity of the two functions and their pointwise quasiderivatives on the compact interval between $c$ and $x$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): on that interval, $u$ is bounded and $rg$ is integrable.

## Proof depends on

- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): apply the one-dimensional real product rule to the component products where the factors are differentiable.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): apply the theorem to the real and imaginary parts of the Wronskian on the compact interval to recover its increment.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=231), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, p. 217, (9.1) and assumptions (i)–(iii); p. 218, Lagrange identity (9.4) and modified Wronskian (9.5).
