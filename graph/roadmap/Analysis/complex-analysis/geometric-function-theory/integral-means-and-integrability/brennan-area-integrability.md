# Brennan's conjecture

Call $\Omega \subseteq \mathbb C$ an [admissible domain](../../../not-yet-classified/brennan-integrability/admissible-domain.md) if it is open and simply connected and has at least two distinct boundary points in the extended complex plane $\mathbb C \cup \{\infty\}$, and call $\phi$ a [conformal map of $\Omega$ onto the open unit disk](../../../not-yet-classified/brennan-integrability/is-conformal-equiv-to-unit-disk.md) $\mathbb D$ if $\phi$ is a bijection of $\Omega$ onto the [open unit disk](../riemann-mapping-theorem/unit-disk.md) $\mathbb D$, complex differentiable at every point of $\Omega$ with $\phi' \ne 0$ there.

The *Brennan conjecture* asserts that for every real $p$ with $4/3 < p < 4$, every admissible domain $\Omega$ and every conformal map $\phi$ of $\Omega$ onto $\mathbb D$,

$$\iint_\Omega |\phi'(z)|^p\,dA(z) < \infty,$$

where $dA$ is planar Lebesgue measure.

## Remarks

The source's claims beyond the statement above. Bertilsson: "Brennan [Bre78] originally formulated it as an estimate for conformal maps $\varphi$ mapping some domain $\Omega$ onto the unit disc: $\iint_\Omega|\varphi'|^q\,dA<\infty$ (1.13) for $\frac43<q<4$." and "By a change of variables (1.13) can be written in terms of $f=\varphi^{-1}$: $\iint_{\mathbb D}|f'|^{2-q}\,dA<\infty$. (1.14)" (Section 1.1).

Bertilsson (Section 1.1, on (1.14)): "When $f$ is a Koebe function, and $q\le\frac43$ or $q\ge4$, this integral diverges. It follows from Feng's and MacGregor's result (1.6) and the distortion estimate (1.2) that the integral is finite if $\frac43<q<3$. Using a harmonic measure argument of Carleson, Brennan increased the upper bound to $3+\varepsilon$. It follows from Pommerenke's estimate (1.10) that (1.14) holds for $\frac43<q<3.399$." Hedenmalm and Shimorin: "The well-known Brennan conjecture is equivalent to the statement that $R_{CM}=2$, which may also be expressed as $B_{\mathcal S}(-2)=1$." (Section 1).

## Related topics

- [Problem 6.94](../../../not-yet-classified/hayman-problem694-source-formulation/statement.md) asks whether the sharp range of universal exponents is exactly $(4/3, 4)$, a stronger statement.

## Sources

- J. E. Brennan, "The integrability of the derivative in conformal mapping", Journal of the London Mathematical Society (2) 18 (1978), 261–272, <https://doi.org/10.1112/jlms/s2-18.2.261>. Its formulation is quoted from Bertilsson, Section 1.1.
- D. Bertilsson, *On Brennan's conjecture in conformal mapping*, doctoral thesis, Royal Institute of Technology, Stockholm (1999), Section 1.1, <https://www.diva-portal.org/smash/get/diva2:8593/FULLTEXT01.pdf>.
- H. Hedenmalm and S. Shimorin, "Weighted Bergman spaces and the integral means spectrum of conformal mappings", Duke Mathematical Journal 127(2) (2005), 341–393, Section 1, <https://doi.org/10.1215/s0012-7094-04-12725-3>.
