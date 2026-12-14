# Convolution with an integrable kernel acts on L² as a Fourier multiplier

Let $h \in L^1(\mathbb{R})$ and $u \in L^2(\mathbb{R})$, and let $\mathcal{F}$ be the Fourier transform on $L^2(\mathbb{R})$ and $\hat h(\omega) = \int h(t) e^{-i\omega t}\, dt$. Then:

1. **Young's inequality.** The convolution $(h * u)(t) = \int h(s)\, u(t - s)\, ds$ converges absolutely for almost every $t$, defines an element of $L^2(\mathbb{R})$, and $\|h * u\|_2 \le \|h\|_1 \|u\|_2$;
2. **Convolution theorem.** $\mathcal{F}(h * u) = \hat h \cdot \mathcal{F} u$ almost everywhere.

So the linear time-invariant system with integrable impulse response $h$ maps finite-energy inputs to finite-energy outputs, with gain at most $\|h\|_1$, and acts in frequency as multiplication by the bounded continuous function $\hat h$.

## Expansion

Clause 1 is the page [Young's inequality for the convolution of an integrable and a square-integrable function on the real line](young-s-inequality-for-l1-and-l2-convolution.md), whose sources write the convolution as $\int h(t - s) \, u(s) \, ds$; the change of variables $s \mapsto t - s$ is the page [Invariance of the lower Lebesgue integral under $x \mapsto g - x$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-left-eq-self.md), used with the page [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md). No source read states clause 2 in the normalization above. E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Clarendon Press, Oxford, 1948, §3.13, Theorem 65, pp. 90–91, states it with the factor $(2\pi)^{-1/2}$ and the kernel $e^{ixy}$: for $f$ square-integrable and $g$ integrable, the resultant $(2\pi)^{-1/2} \int g(u) f(x - u) \, du$ and $F(x) G(x)$ are transforms of the class $L^2$ (§2.1, (2.1.8)–(2.1.9), p. 51; Theorem 48, p. 69). A page for that theorem needs pages for three steps of its printed proof that the graph lacks: the inversion formula (3.1.4) of Plancherel's theorem, integrated (Theorem 48, p. 69); the reciprocal transform of $u \mapsto G(u)(e^{-ixu} - 1)/(-iu)$, which is $y \mapsto \int_y^{x + y} g(\xi) \, d\xi$ for $x > 0$, computed by dominated convergence (pp. 90–91); and differentiation almost everywhere of the indefinite integral of a locally integrable function (p. 91). Clause 2 then also needs the passage from Titchmarsh's normalization to the one above. A second lead is the route by density, from [the convolution theorem for integrable functions](../convolution-theorem.md), the agreement of the two transforms on $L^1 \cap L^2$ (below) and [Plancherel's theorem](../../time-frequency-representations/plancherel-inner-product-identity.md); none of the sources read prints that route.

## Depends on

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the $L^2$ transform on $L^1 \cap L^2$

## Proof depends on

- [Young's inequality for the convolution of an integrable and a square-integrable function on the real line](young-s-inequality-for-l1-and-l2-convolution.md): clause 1.
- [Invariance of the lower Lebesgue integral under $x \mapsto g - x$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-left-eq-self.md): with the next page, from the form of the convolution in the sources of clause 1 to the form above.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): $\left| \int h(s) \, u(t - s) \, ds \right| \le \int |h(s)| \, |u(t - s)| \, ds$.

## Sources

- M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, Cambridge University Press, 2014, <https://www.fourierandwavelets.org/>, Section 4.4.3: convolution in time corresponds to multiplication of Fourier transforms (4.62), proved for $h, x \in L^1(\mathbb{R})$ (p. 368 of the free version v1.1), Parseval's equality (4.71) on $L^2(\mathbb{R})$ (p. 371), and Theorem 4.8 on bounded-input bounded-output stability of filters with integrable impulse response (p. 357); Section 4.4.2 on the extension of the transform to $L^2(\mathbb{R})$ (p. 363).
- B. K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=278), UC San Diego lecture notes, June 9, 2003, §11.1, Proposition 11.12, printed p. 264: clause 1, on $\mathbb{R}^n$ for $L^1 * L^p$, $1 \le p \le \infty$.
- E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Clarendon Press, Oxford, 1948, §3.13, Theorem 65 and the paragraph after its proof, pp. 90–91: clause 2 in Titchmarsh's normalization, and the bound of clause 1. Copy read: the Internet Archive scan of the 1948 edition.
