# The Dirichlet kernels have divergent $L^1$ norms and bounded Fourier coefficients

Let $m$ be normalized arc length on the unit circle $\mathbb T$, so $dm(e^{i\theta})=d\theta/(2\pi)$ over one period. For $N\ge1$ an integer, set $D_N(z)=\sum_{k=-N}^N z^k$ on $\mathbb T$. Write $\widehat{D_N}(j)=\int_{\mathbb T}D_N(z)\overline{z}^{\,j}\,dm(z)$ for $j\in\mathbb Z$. Then

$$
\sup_{j\in\mathbb Z}|\widehat{D_N}(j)|=1\quad\text{for each }N,
\qquad \lim_{N\to\infty}\int_{\mathbb T}|D_N(z)|\,dm(z)=+\infty.
$$

## Depends on

- [Unit circle in the plane](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): use the invariant measure of total mass one on the circle.
- [Partial Fourier sums](../fej-r-kernel-and-fej-r-s-theorem/partial-fourier-sum.md): the character and coefficient definitions, with period $2\pi$.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the integral of $|D_N|$ is its $L^1$ norm.
- [The sequence space $c_0$](../../../banach-spaces/sequence-spaces/duals-of-p-and-c/c0.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Integral of a Fourier character](../fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md)
- [Conditional convergence of the Dirichlet integral on $(1, \infty)$](../../../real-functions/integration/improper-integrals/dirichlet-integral-conditionally-converg.md): it is the integral of the absolute value that diverges.

## Expansion

- Prove that $D_N(e^{i\theta}) = \sin((N + \tfrac12)\theta) / \sin(\tfrac12 \theta)$ for every real $\theta$ that is not an integer multiple of $2\pi$ (used without proof in Driver, 2003, proof of Proposition 28.11, (28.3), p. 603).
- Prove that $\int_{\mathbb T} |D_N|\, dm \ge \tfrac{2}{\pi} \int_0^{(N + 1/2)\pi} \tfrac{|\sin y|}{y}\, dy$ (Driver, 2003, proof of Proposition 28.11, p. 603).
- Prove that $\int_0^X \tfrac{|\sin y|}{y}\, dy \to \infty$ as $X \to \infty$ (used without proof in Driver, 2003, proof of Proposition 28.11, p. 603).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=616), UC San Diego lecture notes, June 9, 2003, §28.1.1, definition of the Dirichlet kernel, p. 602; proof of Proposition 28.11, (28.3) and the estimate following it, p. 603; proof of Lemma 28.12, final paragraph after (28.4), p. 604.
