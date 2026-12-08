# Kraetzer's conjecture

For an injective holomorphic map $f$ of the open unit disk $\mathbb D$ with $f(0)=0$, $f'(0)=1$ and bounded image, set $I_f(t,r)=\frac1{2\pi}\int_{-\pi}^{\pi}|f'(re^{i\theta})|^t\,d\theta$, let $\beta_f(t)$ be the infimum of the $\beta$ such that $I_f(t,r)=O\big((1-r)^{-\beta}\big)$ as $r\to1^-$, and let $B_b(t)$ be the supremum of $\beta_f(t)$ over all such $f$, the universal integral means spectrum for bounded maps.

The *Kraetzer conjecture* asserts that $B_b(t)=t^2/4$ for $-2\le t\le2$.

## Depends on

- [Normalized univalent functions](../hadamard-products-of-univalent-functions/class-s.md).

## Remarks

**The source's formulation.** Bertilsson: "Let $B_b(t)$ be the universal integral means spectrum for bounded conformal maps, with an analogous definition as $B(t)$." Of Kraetzer's computer experiments he writes: "The results led Kraetzer to conjecture that $B_b(t)=\frac{t^2}{4}$ for $-2\le t\le2$. Kraetzer's conjecture implies Brennan's conjecture $B(-2)=1$, the Carleson-Jones conjecture as well as (1.11)." (Section 1.1). Hedenmalm and Shimorin: "we have not been able to settle the part of the so-called Kraetzer conjecture (see [10, page 309]) that applies to $B_{\mathcal S}$; this conjecture claims that $B_\Sigma(t)=\frac{t^2}{4}$, $-2\le t\le2$" (Section 1), where $\Sigma$ is their class of conformal maps $\varphi$ of the exterior disk $\{1<|z|\le+\infty\}$ with $\varphi(z)=z+O(1)$ as $|z|\to+\infty$, and $B_\Sigma$ its universal integral means spectrum; they note that Makarov's comparison of spectra, stated for bounded maps, carries over to $\Sigma$ since "these classes are sufficiently similar" (Section 1).

**Unrefereed claims.** An unrefereed manuscript by OpenAI, "[A strict inverse-first-power bound for univalent functions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-strict-inverse-first-power-bound-for-univalent-functions-September-24-2026/paper.pdf)" (24 September 2026), claims: "We prove a uniform upper bound for inverse-first-power integral means of normalized univalent disk maps with exponent strictly below 1/4. Consequently, the bounded universal integral-means spectrum satisfies $B_b(-1)<1/4$, disproving Kraetzer's conjectured spectrum at $p=-1$." (Abstract). An unrefereed preprint by I. Binder, O. Ivrii, I. Prause and S. Smirnov, "Brennan's Conjecture and the Universal Integral Means Spectrum" ([arXiv:2610.23853](https://arxiv.org/abs/2610.23853), 16 October 2026), says that the OpenAI manuscripts are "disproving Kraetzer's more general $t^2/4$ conjecture" (Abstract).

## Sources

- P. Kraetzer, "Experimental bounds for the universal integral means spectrum of conformal maps", Complex Variables, Theory and Application 31(4) (1996), 305–309, <https://doi.org/10.1080/17476939608814969>. Its conjecture is quoted from Bertilsson, Section 1.1, and from Hedenmalm and Shimorin, Section 1.
- D. Bertilsson, *On Brennan's conjecture in conformal mapping*, doctoral thesis, Royal Institute of Technology, Stockholm (1999), Section 1.1, <https://www.diva-portal.org/smash/get/diva2:8593/FULLTEXT01.pdf>.
- H. Hedenmalm and S. Shimorin, "Weighted Bergman spaces and the integral means spectrum of conformal mappings", Duke Mathematical Journal 127(2) (2005), 341–393, Section 1, <https://doi.org/10.1215/s0012-7094-04-12725-3>.
