# Closed form and small-b limit of the orientation-averaged helium-3 signal

In the [anisotropic diffusion model of the helium-3 signal in acinar airways](anisotropic-diffusion-model-of-the-helium-3-signal-in-acinar-airways.md),
with $D_L > D_T > 0$, for every $b > 0$

$$S(b) = S_0 \exp(-b \bar D) \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2} \exp\Bigl(\frac{b D_{AN}}{3}\Bigr)\, \Phi\bigl[(b D_{AN})^{1/2}\bigr] = S_0\, e^{-b D_T} \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2} \Phi\bigl[(b D_{AN})^{1/2}\bigr],$$

where $\Phi = 1 - \operatorname{erfc}$ is the error function. Writing $\mathrm{ADC}(b) = -\frac1b \ln\bigl(S(b)/S_0\bigr)$,

$$\lim_{b \to 0^+} \mathrm{ADC}(b) = \bar D .$$

## Depends on

- [Anisotropic diffusion model of the helium-3 signal in acinar airways](anisotropic-diffusion-model-of-the-helium-3-signal-in-acinar-airways.md),
  for the signal integral
- [Complementary error function](<../../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc.md>), for the error function in the statement

## Proof depends on

- [Complementary error function](<../../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc.md>), for the evaluation of the orientation integral
- [Parameter derivative of a fixed-interval integral](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md), for the small-b limit

## Expansion

The source obtains the closed form by averaging the single-airway signal over the uniform orientation density
$\sin\alpha/2$, and states that the apparent diffusion coefficient approaches the orientation-averaged diffusivity
$\bar D$ only in the limit of vanishing $b$.

## Sources

- D. A. Yablonskiy, A. L. Sukstanskii, J. C. Leawoods, D. S. Gierada, G. L. Bretthorst, S. S. Lefrak, J. D. Cooper and M. S. Conradi, "Quantitative in vivo assessment of lung microstructure at the alveolar level with hyperpolarized ³He diffusion MRI", *Proceedings of the National Academy of Sciences* 99(5) (2002), 3111–3116, <https://doi.org/10.1073/pnas.052594699>; published version (open access; PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC122481/>), Theory, Equation 5 (the closed form with the error function, after the averaging over $g(\alpha) = \sin\alpha/2$: "Therefore, the signal $S$ can be written as") and the Discussion: the ADC "approaches the true orientation-average value $\bar D$ from below only in the limit of vanishing $b$". The hypothesis $D_L > D_T > 0$ is a page restriction, under which $(bD_{AN})^{1/2}$ is real.
- A. Sukstanskii and D. Yablonskiy, "In vivo lung morphometry with hyperpolarized 3He diffusion MRI: Theoretical background", *Journal of Magnetic Resonance* 190(2) (2008), 200–210, <https://doi.org/10.1016/j.jmr.2007.10.015>; accepted author manuscript in PubMed Central (<https://pmc.ncbi.nlm.nih.gov/articles/PMC2258216/>); equation numbers are those of that manuscript: Equation (2), the orientation-averaged signal in the second form displayed above.
