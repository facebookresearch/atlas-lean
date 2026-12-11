# Support of the image measure as multiplier spectrum

Let $\mu$ be a finite positive Borel measure on $\mathbb R$. For a real Borel function $f$, let $M_f$ act by multiplication on $L^2(\mu;\mathbb C)$ with domain $\{h:fh\in L^2(\mu),\ h\in L^2(\mu)\}$. Its spectrum is the closed support of the measure $\nu(B)=\mu(f^{-1}(B))$. Thus a real number $y$ lies in the spectrum exactly when

$$\mu\{x:|f(x)-y|<\varepsilon\}>0\qquad\text{for every }\varepsilon>0.$$

No injectivity or boundedness of $f$ is assumed.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Essential range](../multiplication-operators-on-l/essential-range.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the maximal real multiplication operator is self-adjoint, so its spectrum is real. For a point separated almost everywhere from the multiplier values, multiplication by the reciprocal of $f-y$ is a bounded two-sided inverse with range in the domain, since $f/(f-y)=1+y/(f-y)$ there.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/separable-unbounded-spectral-multiplication.md): if every preimage of a neighborhood of $y$ has positive mass, normalize the indicators of $\{|f-y|<1/n\}$ in $L^2$. They are in the maximal domain since $f$ is bounded on those sets; their residual norms are at most $1/n$, contradicting a bounded inverse.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=125), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.2, (3.64)–(3.69), Lemma 3.11, (3.72), p. 113, and its support test on p. 114; §3.1, Theorem 3.7, (3.55), p. 110.
