# Energy completion of classical Dirichlet data

Complete $D_0=\{f\in C^2[0,\pi]:f(0)=f(\pi)=0\}$ in $\|f\|_A=(\|f'\|_2^2+\|f\|_2^2)^{1/2}$. Under its identification by spatial $L^2$ limits, this completion is $H^1_0(0,\pi)$: it consists of the $L^2$ classes that admit an absolutely continuous representative on $[0,\pi]$ with square-integrable derivative and both endpoint values zero.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Dirichlet energy norm on classical interval data](dirichlet-energy-norm-on-classical-interval-data.md)

## Proof depends on

- [Smooth primitives after subtracting the derivative mean](smooth-primitives-after-subtracting-the-derivative-mean.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): extend the derivative by zero to the real line and approximate its real and imaginary parts in $L^2$; restrict the smooth approximants to the interval before subtracting their means.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): convergence in $L^2$ of derivatives implies uniform convergence of their left primitives on this finite interval.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Expansion

Attach the forward inclusion after (2.55), p. 78: completeness of complex $L^2(0,\pi)$ gives limits $f$ and $h$ of the Cauchy sequences of functions and derivatives. Their left primitives converge uniformly to $F(x)=\int_0^x h(t)\,dt$, so $F=f$ almost everywhere, $F(0)=F(\pi)=0$, and (2.117)–(2.120) give $F'=h$ almost everywhere. This identifies the $L^2$ class, not an arbitrary pointwise representative.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=90), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, (2.47)–(2.49), p. 77; interval example part (ii), (2.55) and the approximation concluding on p. 79; §2.7, (2.120)–(2.122) and Lemma 2.31, pp. 95–96. For the completeness input, see [pinned Mathlib’s complete-space instance for $L^p$, $1\le p$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean#L387-L389), with $p=2$ and complex scalars.
