# When squaring preserves a single spectral coordinate

Let $\mu$ be a finite positive Borel measure on $\mathbb R$ and $q(x)=x^2$. Push forward the restrictions of $\mu$ to $[0,\infty)$ and $(-\infty,0)$ by $q$, obtaining measures $\nu_+$ and $\nu_-$ on $[0,\infty)$. Put $\nu=\nu_++\nu_-$. All $L^2$ spaces here consist of complex-valued square-integrable classes. Then the isometry

$$
J:L^2(\nu)\longrightarrow L^2(\mu),\qquad Jg(x)=g(x^2),
$$

is onto **if and only if** $\nu_+$ and $\nu_-$ are mutually singular. The unitary spectral coordinates for multiplication by $x^2$ are the pair $Vh=\big(h(\sqrt y),\,h(-\sqrt y)\big)$, $y\in[0,\infty)$, which defines a unitary map $V$ from $L^2(\mu)$ onto $L^2(\nu_+)\oplus L^2(\nu_-)$; in general $L^2(\mu)$ is not unitarily equivalent to $L^2(\nu)\oplus L^2(\nu)$. The first branch includes any atom at zero; the second has none. In the pair of coordinates $Vh$ the operator multiplies both functions by the variable $y$, on their maximal multiplication domains.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Mutually singular vector measures](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/mutually-singular-measures/mutually-singular.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)

## Proof depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)

## Expansion

A good expansion links:

- integration against an image measure, $\int F\,d(\phi_*\rho)=\int F\circ\phi\,d\rho$ for Borel $F\ge0$ (Teschl, §3.2, (3.70));
- the identities $\int F\,d\nu_\pm=\int F(x^2)\,d\mu(x)$ over $[0,\infty)$ and $(-\infty,0)$, and $\int F\,d\nu=\int F(x^2)\,d\mu(x)$ over $\mathbb R$;
- [mutual singularity](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/mutually-singular-measures/mutually-singular.md) of two positive measures as a Borel set $D$ with $\nu_+(Y\setminus D)=0$ and $\nu_-(D)=0$;
- a page defining multiplication by a real Borel function on its maximal domain in $L^2$ of a measure;
- the unitary map $V$ onto $L^2(\nu_+)\oplus L^2(\nu_-)$ and its identity $VTV^{-1}=M_y\oplus M_y$ on maximal domains;
- the example $\mu=\delta_0$, where $L^2(\mu)$ is one-dimensional and $L^2(\nu)\oplus L^2(\nu)$ is two-dimensional.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=125), AMS Graduate Studies in Mathematics 157 (2014), §3.2, printed p. 113, (3.67) for the image (pushforward) measure and (3.70) for composition with the change of variable. The main result is derived here.
