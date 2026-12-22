# $L^2$ Fourier transforms as limits of integrals over balls

Let $dm$ be ordinary Lebesgue measure on $\mathbb R^n$, and let $f\in L^2(\mathbb R^n,dm;\mathbb C)$. Write $\mathcal F_2$ and $\mathcal F_2^{-1}$ for the mutually inverse linear isometries obtained by extending the Fourier integrals from Schwartz functions (smooth functions all of whose derivatives, including order zero, decay faster than every inverse power). The forward and inverse integrals have phases $e^{-ix\cdot\xi}$ and $e^{ix\cdot\xi}$, respectively, and prefactor $(2\pi)^{-n/2}$. For $R>0$ define

$$
I_R^\pm(\xi)=(2\pi)^{-n/2}\int_{\{x\in\mathbb R^n:\,|x|\le R\}}
                      f(x)e^{\pm i x\cdot\xi}\,dm(x).
$$

As $R\to\infty$, both limits are taken in the square-integrable norm of the frequency variable:

$$
\|I_R^--\mathcal F_2 f\|_2\longrightarrow0,
\qquad
\|I_R^+-\mathcal F_2^{-1}f\|_2\longrightarrow0.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md): use the character with angular frequency $\xi$ and its inverse.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md): convergence here is measured in the $L^2$ norm.

## Proof depends on

- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): on each finite-volume ball, the square-integrable input is integrable.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Mollification](../../function-spaces/sobolev-spaces-and-variational-foundations/mollification.md): Driver smooths the truncated input with a compactly supported approximate identity.
- [L¹ integral upper bound of a character Fourier value](../continuous-character-fourier-integrals/norm-fourier-integral-le-integral-norm.md)
- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md): the ordinary transform on the dense test class from which the forward map is extended, after the frequency normalization is matched.
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md): the $L^2$ isometry gives continuity of the two transforms after matching the frequency convention.

## Expansion

- Prove that, for $f_R = f 1_{\{|x| \le R\}}$, a smooth function $\varphi$ vanishing outside a [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) set with $\int \varphi\, dm = 1$, and $\varphi_k(x) = k^n \varphi(kx)$, each convolution $f_R * \varphi_k$ is smooth and vanishes outside a compact set (stated without proof in Driver, 2003, proof of Corollary 32.13, item 2, p. 690).
- Prove that $f_R * \varphi_k \to f_R$ in $L^1$ (stated without proof in Driver, 2003, proof of Corollary 32.13, item 2, p. 690).
- Prove that $f_R * \varphi_k \to f_R$ in $L^2$ (stated without proof in Driver, 2003, proof of Corollary 32.13, item 2, p. 690).
- Prove that the Fourier transforms of $f_R * \varphi_k$ converge uniformly to the Fourier integral of $f_R$, since the Fourier transform is continuous on $L^1$ (stated without proof in Driver, 2003, proof of Corollary 32.13, item 2, p. 690).
- Prove that the Fourier transforms of $f_R * \varphi_k$ converge in $L^2$ to $\mathcal F_2 f_R$ (Driver, 2003, proof of Corollary 32.13, item 2, p. 690).
- Prove that $\mathcal F_2 f_R$ equals the Fourier integral of $f_R$ [almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md), comparing the two limits of the transforms of $f_R * \varphi_k$ (stated without proof in Driver, 2003, proof of Corollary 32.13, item 2, p. 690).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=704), UC San Diego lecture notes, June 9, 2003, §32.3, Corollary 32.13(1)–(2), equations (32.14)–(32.15) and proof of item 2, printed p. 690; Notation 32.1, p. 683, and §32.1, Definition 32.2, equations (32.2)–(32.3), p. 684. For Schwartz functions see §32.2, Definitions 32.5–32.6, p. 687.

## Related topics

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the one-dimensional agreement result for data in both spaces.
