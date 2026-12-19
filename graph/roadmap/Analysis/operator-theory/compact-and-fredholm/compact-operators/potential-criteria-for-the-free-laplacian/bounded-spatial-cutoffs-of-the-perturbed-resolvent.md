# Bounded spatial cutoffs of the perturbed resolvent

Let $H_0=-\Delta$ on $L^2(\mathbb R^n;\mathbb C)$, $n\ge1$, with domain $H^2(\mathbb R^n)$. Suppose the real potential $V$ is bounded Borel and vanishes at infinity when $n>3$. When $n\le3$, allow $V=V_1+V_2$ with $V_1$ bounded Borel and vanishing at infinity and $V_2\in L^2(\mathbb R^n)$. Vanishing at infinity here is a tail bound and does not require continuity. Set $H=H_0+V$ on $H^2(\mathbb R^n)$. For each bounded Borel set $\Omega\subset\mathbb R^n$ and nonreal $z$, the operator $\mathbf1_\Omega(H-zI)^{-1}$ is compact. In particular multiplication by the indicators of the balls $B_N(0)$ gives a strongly identity-approximating sequence of bounded localization operators with compact resolvent products. These are not assertions that multiplication by the indicators themselves is compact.

## Depends on

- [Fourier realization of the negative Laplacian](../../../integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Compactness of products of multiplication and Fourier multipliers](../../../integral-and-multiplication/free-laplacian/products-of-position-and-fourier-multipliers.md): the bounded spatial cutoff of the free resolvent is compact.
- [Decaying and square-integrable potential terms](decaying-and-square-integrable-potential-terms.md): apply the relative compactness conclusion also to the bounded, compactly supported multiplier $K=\mathbf1_\Omega$ with reference $H_0$. The source transfers this to $H$ by (6.40): $KR_H(z)=KR_0(z)(I-VR_H(z))$. The right factor is bounded: $R_H(z)$ maps into $D(H)=H^2$ boundedly in the graph norm, the two graph norms are equivalent, and $V$ is bounded in the free graph norm.
- [Multiplication operator on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): the ball indicators have multiplier norm at most one; for each $u\in L^2$ the squared norm of the error is its squared mass outside the expanding ball, which tends to zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=270), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.1, Corollary 10.3, p. 258; (7.46) after Lemma 7.21, p. 201, and the change-of-reference identity (6.40) of Lemma 6.23, p. 173.
