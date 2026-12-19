# Weighted spectral integrability of the left solution

Let $A$ be a real separated self-adjoint realization of $-u''+qu$ in $L^2((a,b),dx)$, with $q$ real and locally integrable. The left endpoint $a$ is finite and regular, so $q$ is integrable up to $a$. Solutions and their first derivatives are locally absolutely continuous. For an angle $0\le\alpha<\pi$, use the left boundary condition $\cos\alpha\,u(a)-\sin\alpha\,u'(a)=0$. Denote by $s(\lambda,\cdot)$ the solution with left data $(s(a),s'(a))=(\sin\alpha,\cos\alpha)$ at energy $\lambda$, and by $\mu$ its scalar spectral measure: the unitary spectral transform uses $s(\lambda,x)$ as its real-energy kernel. The right endpoint carries the separated boundary condition of $A$ if one is required. For each interior $x$ and each real $\gamma>1/2$,

$$\int_{\mathbb R}\frac{|s(\lambda,x)|^2}{(1+|\lambda|)^\gamma}\,d\mu(\lambda)<\infty.$$

The integration is over energy, at a fixed spatial point. The statement is about the solution normalized at the same angle as the spectral measure; it does not require $s(\lambda,\cdot)$ to be square integrable in space.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Weighted tail test on the imaginary axis](../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/weighted-tail-test-on-the-imaginary-axis.md): apply it with zero linear term to the diagonal spectral measure for $1/2<\gamma<2$. The two weights $1+|\lambda|^\gamma$ and $(1+|\lambda|)^\gamma$ are comparable. Larger exponents follow by domination.
- [Oscillatory asymptotics on the positive energy axis](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/local-determination-by-the-weyl-coefficient/oscillatory-asymptotics-on-the-positive-energy-axis.md): the solution with the prescribed angle is $s_\alpha=\sin\alpha\,c_0+\cos\alpha\,s_0$.
- [High-energy asymptotics of the Weyl coefficient](high-energy-asymptotics-of-the-weyl-coefficient.md)
- [Imaginary-axis estimate for the diagonal spectral measure](imaginary-axis-estimate-for-the-diagonal-spectral-measure.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=253), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.4, (9.84), p. 241, referring to (9.79)–(9.80), p. 239, and §3.4, Lemma 3.30, p. 127; normalization (9.44)–(9.47), p. 234, and scalar measure in Theorem 9.17, p. 237.
