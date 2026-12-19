# Two-sided estimate at the matching norm scale

Fix a real energy $\lambda$ and the regular-left, limit-point-right Weyl problem. Write $S_x=\|s_\alpha(\lambda,\cdot)\|_x$ and $C_x=\|c_\alpha(\lambda,\cdot)\|_x$. The relation $\varepsilon=(2S_xC_x)^{-1}$ pairs $a<x<b$ bijectively with $0<\varepsilon<\infty$. At matched $x,\varepsilon$ it gives

$$5-\sqrt{24}\ \le\ |m_\alpha(\lambda+i\varepsilon)|\,S_x/C_x\ \le\ 5+\sqrt{24}.$$

The ratio uses the norms of the two solutions at the real energy, while the Weyl coefficient is evaluated above it.

## Depends on

- [Endpoint normalization of the Weyl solution](endpoint-normalization-of-the-weyl-solution.md)
- [Truncated norms and sequential subordinacy](truncated-norms-and-sequential-subordinacy.md)
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bound the two separated terms of the variation-of-parameters integral by the truncated weighted norms.
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): the reverse triangle inequality for the truncated weighted norm bounds the norm of the real-energy combination below by the absolute difference of the two term norms in the proof of (9.91).
- [Two independent real-energy solutions cannot both be square integrable at a limit-point endpoint](two-real-energy-solutions-at-a-limit-point-endpoint.md)
- [Weighted variation of parameters for a change of spectral parameter](weighted-variation-of-parameters-for-a-change-of-spectral-parameter.md)

## Expansion


The limit-point obstruction supplies the divergence input for the scale correspondence (9.90), and weighted variation of parameters gives the integral representation for comparing solutions at the two energies. Attach the Weyl imaginary-part identity (9.56) and the truncated-norm argument in the proof of Lemma 9.23 that gives (9.91) and the two numerical bounds.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=254), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.5, Lemma 9.23, (9.89)–(9.91) and its proof, p. 242; §9.3, Lemma 9.14, (9.56), p. 235; §9.1, Lemma 9.2, (9.10), pp. 219–220. For the limit-point input to the correspondence in (9.90), see Theorem 9.9, p. 227.
