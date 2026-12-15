# Brennan's conjecture

Let $W\subsetneq\mathbb C$ be a simply connected domain and $\phi$ a conformal map of $W$ onto the open unit disk $\mathbb D$.

The *Brennan conjecture* asserts that $\iint_W|\phi'|^s\,dA<\infty$ for every real $s$ with $4/3<s<4$, where $dA$ is planar Lebesgue area.

## Depends on

- [Open unit disk](../riemann-mapping-theorem/unit-disk.md).

## Remarks

**The source's formulation.** Bertilsson (Section 1.1): Brennan's original version [Bre78] concerns a conformal map $\varphi$ of a domain $\Omega$ onto the unit disc, $\iint_\Omega|\varphi'|^q\,dA<\infty$ (1.13) for $\frac43<q<4$; the change of variables to $f=\varphi^{-1}$ turns (1.13) into $\iint_{\mathbb D}|f'|^{2-q}\,dA<\infty$ (1.14).

**Known results.** Bertilsson (Section 1.1), for the integral (1.14): for a Koebe function it diverges when $q\le\frac43$ or $q\ge4$; Feng and MacGregor's result (1.6) with the distortion estimate (1.2) makes it finite for $\frac43<q<3$; Carleson's harmonic-measure argument let Brennan push the upper limit to $3+\varepsilon$; and Pommerenke's estimate (1.10) yields (1.14) for $\frac43<q<3.399$. Hedenmalm and Shimorin (Section 1) recall that Brennan's familiar conjecture amounts to $R_{CM}=2$, or equivalently to $B_{\mathcal S}(-2)=1$.

**Unrefereed claims.** [OpenAI's unrefereed preprint (2026)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf) claims a proof of the statement above. An unrefereed preprint by I. Binder, O. Ivrii, I. Prause and S. Smirnov, "Brennan's Conjecture and the Universal Integral Means Spectrum" ([arXiv:2610.23853](https://arxiv.org/abs/2610.23853), 16 October 2026), says that the OpenAI manuscripts establish "Brennan's celebrated conjecture" and gives "a drastically shorter proof of a significantly stronger statement" (Abstract).

## Sources

- J. E. Brennan, "The integrability of the derivative in conformal mapping", Journal of the London Mathematical Society (2) 18 (1978), 261–272, <https://doi.org/10.1112/jlms/s2-18.2.261>. Its formulation is quoted from Bertilsson, Section 1.1.
- D. Bertilsson, *On Brennan's conjecture in conformal mapping*, doctoral thesis, Royal Institute of Technology, Stockholm (1999), Section 1.1, <https://www.diva-portal.org/smash/get/diva2:8593/FULLTEXT01.pdf>.
- H. Hedenmalm and S. Shimorin, "Weighted Bergman spaces and the integral means spectrum of conformal mappings", Duke Mathematical Journal 127(2) (2005), 341–393, Section 1, <https://doi.org/10.1215/s0012-7094-04-12725-3>.
