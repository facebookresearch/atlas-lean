# Two failures of pointwise spectral mapping for the position operator

Let $A$ be multiplication by $x$ on complex $L^2(\mathbb R,dx)$, with $D(A)=\{u:xu\in L^2\}$. Its spectrum is $\mathbb R$. The following bounded functions illustrate two different distinctions between the spectrum of $f(A)$ and the pointwise image of $\sigma(A)$.

- For the Borel function $f=1_{\{0\}}$, the closed image $\overline{f(\sigma(A))}$ is $\{0,1\}$, but $\sigma(f(A))=\{0\}$.
- For the continuous function $g(x)=x/(1+|x|)$, the image $g(\sigma(A))$ is $(-1,1)$, but $\sigma(g(A))=[-1,1]$.

In the first example taking the closure of the pointwise image is not enough. In the second it is exactly what is needed.

## Expansion

A good expansion links:

- A page for the position operator: multiplication by $x$ on $L^2(\mathbb R,dx)$ with domain $\{u:xu\in L^2\}$ is self-adjoint and has spectrum $\mathbb R$.
- A page for the Borel functional calculus of the position operator: $h(A)$ is multiplication by $h$ for every bounded Borel $h$.
- A page for the essential range of a continuous function on $\mathbb R$ with respect to Lebesgue measure: it is the closure of the function's image.
- [Projection-valued measures](../spectral-measures-and-integrals/projection-valued-measures.md), for the projection-valued measure $E\mapsto M_{1_E}$ of the position operator.
- [Spectrum of an L² multiplication operator with measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm-of-measurable.md), for $\sigma(M_h)$ as the essential range of $h$.
- [The essential range is invariant under almost-everywhere equality](../../integral-and-multiplication/multiplication-operators-on-l/essential-range-congr-ae.md) and [Essential range of a constant function](../../integral-and-multiplication/multiplication-operators-on-l/essential-range-const.md), for the first example.
- [Points outside the essential range](../../integral-and-multiplication/multiplication-operators-on-l/not-mem-essential-range-iff.md), for the second example.

## Depends on

- [Essential range](../../integral-and-multiplication/multiplication-operators-on-l/essential-range.md)
- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [Multiplication operators with almost everywhere equal multipliers coincide](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm-congr-ae.md)
- [Spectrum of an L² multiplication operator with measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm-of-measurable.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.67)–(3.73), pp. 113–114, for multiplication by a function of the spectral coordinate. The main result is derived here.
