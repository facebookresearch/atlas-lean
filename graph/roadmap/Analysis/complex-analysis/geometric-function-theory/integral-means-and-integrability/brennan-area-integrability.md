# Brennan's conjecture

Let $W\subsetneq\mathbb C$ be a simply connected domain and $\phi$ a conformal map of $W$ onto the open unit disk $\mathbb D$.

The *Brennan conjecture* asserts that $\iint_W|\phi'|^s\,dA<\infty$ for every real $s$ with $4/3<s<4$, where $dA$ is planar Lebesgue area.

## Depends on

- [Open unit disk](../riemann-mapping-theorem/unit-disk.md).

## Remarks

**The source's formulation.** Bertilsson: "Brennan [Bre78] originally formulated it as an estimate for conformal maps $\varphi$ mapping some domain $\Omega$ onto the unit disc: $\iint_\Omega|\varphi'|^q\,dA<\infty$ (1.13) for $\frac43<q<4$." and "By a change of variables (1.13) can be written in terms of $f=\varphi^{-1}$: $\iint_{\mathbb D}|f'|^{2-q}\,dA<\infty$. (1.14)" (Section 1.1).

**Known results.** In Bertilsson's words (Section 1.1), for the integral (1.14): "When $f$ is a Koebe function, and $q\le\frac43$ or $q\ge4$, this integral diverges. It follows from Feng's and MacGregor's result (1.6) and the distortion estimate (1.2) that the integral is finite if $\frac43<q<3$. Using a harmonic measure argument of Carleson, Brennan increased the upper bound to $3+\varepsilon$. It follows from Pommerenke's estimate (1.10) that (1.14) holds for $\frac43<q<3.399$." Hedenmalm and Shimorin: "The well-known Brennan conjecture is equivalent to the statement that $R_{CM}=2$, which may also be expressed as $B_{\mathcal S}(-2)=1$." (Section 1).

**Unrefereed claims.** An unrefereed manuscript by OpenAI, "[Brennan's conjecture and sharp inverse-square integral means](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf)" (24 September 2026), claims a proof: "We prove Brennan's conjecture: if a simply connected plane domain admits a conformal bijection $\varphi$ onto the unit disk, then $|\varphi'|^s$ is area-integrable for every $4/3<s<4$. We also prove the sharp inverse-square integral-means exponent $B_{\mathcal S}(-2)=1$ for the normalized schlicht class $\mathcal S$." (Abstract). An unrefereed preprint by I. Binder, O. Ivrii, I. Prause and S. Smirnov, "Brennan's Conjecture and the Universal Integral Means Spectrum" ([arXiv:2610.23853](https://arxiv.org/abs/2610.23853), 16 October 2026), says that the OpenAI manuscripts establish "Brennan's celebrated conjecture" and gives "a drastically shorter proof of a significantly stronger statement" (Abstract).

## Sources

- J. E. Brennan, "The integrability of the derivative in conformal mapping", Journal of the London Mathematical Society (2) 18 (1978), 261–272, <https://doi.org/10.1112/jlms/s2-18.2.261>. Its formulation is quoted from Bertilsson, Section 1.1.
- D. Bertilsson, *On Brennan's conjecture in conformal mapping*, doctoral thesis, Royal Institute of Technology, Stockholm (1999), Section 1.1, <https://www.diva-portal.org/smash/get/diva2:8593/FULLTEXT01.pdf>.
- H. Hedenmalm and S. Shimorin, "Weighted Bergman spaces and the integral means spectrum of conformal mappings", Duke Mathematical Journal 127(2) (2005), 341–393, Section 1, <https://doi.org/10.1215/s0012-7094-04-12725-3>.
