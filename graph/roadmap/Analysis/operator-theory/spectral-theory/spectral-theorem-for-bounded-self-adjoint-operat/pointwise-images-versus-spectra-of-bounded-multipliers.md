# Two failures of pointwise spectral mapping for the position operator

Let $A$ be multiplication by $x$ on complex $L^2(\mathbb R,dx)$, with $D(A)=\{u:xu\in L^2\}$. Its spectrum is $\mathbb R$. The following bounded functions illustrate two different distinctions between the spectrum of $f(A)$ and the pointwise image of $\sigma(A)$.

- For the Borel function $f=1_{\{0\}}$, the closed image $\overline{f(\sigma(A))}$ is $\{0,1\}$, but $\sigma(f(A))=\{0\}$.
- For the continuous function $g(x)=x/(1+|x|)$, the image $g(\sigma(A))$ is $(-1,1)$, but $\sigma(g(A))=[-1,1]$.

In the first example taking the closure of the pointwise image is not enough. In the second it is exactly what is needed.

## Depends on

- [Essential range](../../integral-and-multiplication/multiplication-operators-on-l/essential-range.md): a value belongs to the essential range when every neighborhood of it has an inverse image of positive measure.

## Proof depends on

- [Spectral integration against a projection-valued measure](../spectral-integration-against-a-pvm.md): for the coordinate operator, the projections are multiplication by indicators $1_E$. They are orthogonal projections, and on disjoint unions strong additivity follows by integrating $|u|^2$ over the disjoint sets. Their spectral integral of $x$ acts by multiplication by $x$, with the stated domain by truncation. Thus bounded Borel functions of $A$ act by their corresponding multipliers. To see $\sigma(A)=\mathbb R$ directly, for $z\notin\mathbb R$ multiplication by $(x-z)^{-1}$ is bounded and lands in $D(A)$ because $x/(x-z)$ is bounded. It inverts $A-zI$. For real $a$, unit-normalize the indicator of $(a-\varepsilon,a+\varepsilon)$: it belongs to $D(A)$ and its image under $A-aI$ has norm at most $\varepsilon$. No bounded inverse can exist.
- [Multiplication operators with almost everywhere equal multipliers coincide](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm-congr-ae.md): $f$ is zero almost everywhere for Lebesgue measure, so $f(A)$ is the zero operator. Its spectrum on this nonzero space is $\{0\}$ although $f(0)=1$.
- [Spectrum of an L² multiplication operator with measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm-of-measurable.md): the spectrum of $g(A)$ is the essential range of its bounded measurable symbol. The function $g$ is continuous, strictly increasing, and tends to $-1$ and $1$ at the two spatial ends without attaining either. Every neighborhood of a point in $[-1,1]$ contains a value in $(-1,1)$ and has a nonempty open inverse image, hence positive measure. A point outside the closed interval has a neighborhood with empty inverse image.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=129), AMS Graduate Studies in Mathematics 157 (2014), §3.2, Problem 3.17, printed p. 117. Finding a function for which even the closed image is wrong, and a continuous one for which the unclosed image is wrong, is posed as an exercise in Problem 3.17. The two functions and their verification above are supplied here. See also (3.67)–(3.73), pp. 113–114, for multiplication by a function of the spectral coordinate.
