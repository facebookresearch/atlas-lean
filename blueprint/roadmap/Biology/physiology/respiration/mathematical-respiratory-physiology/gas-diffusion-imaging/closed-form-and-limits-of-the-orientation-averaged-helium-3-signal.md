# Closed form and limits of the orientation-averaged helium-3 signal

In the [anisotropic diffusion model of the helium-3 signal in acinar airways](anisotropic-diffusion-model-of-the-helium-3-signal-in-acinar-airways.md),
with $D_L > D_T > 0$, for every $b > 0$

$$S(b) = S_0 \exp(-b \bar D) \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2} \exp\Bigl(\frac{b D_{AN}}{3}\Bigr)\, \Phi\bigl[(b D_{AN})^{1/2}\bigr] = S_0\, e^{-b D_T} \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2} \Phi\bigl[(b D_{AN})^{1/2}\bigr],$$

where $\Phi$ is the error function. Writing $\mathrm{ADC}(b) = -\frac1b \ln\bigl(S(b)/S_0\bigr)$,

$$\lim_{b \to 0^+} \mathrm{ADC}(b) = \bar D, \qquad \lim_{b \to \infty} \mathrm{ADC}(b) = D_T = \min\{D_L, D_T\}.$$

So the initial decay carries the orientation-averaged diffusivity and the anisotropy governs the departure from
exponential decay.

## Depends on

- [Anisotropic diffusion model of the helium-3 signal in acinar airways](anisotropic-diffusion-model-of-the-helium-3-signal-in-acinar-airways.md),
  for the signal integral

## Proof depends on

- [Complementary error function](<../../../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc.md>): the substitution $u = (b D_{AN})^{1/2} \cos\alpha$ turns the orientation integral into
  $\int_0^{(bD_{AN})^{1/2}} e^{-u^2} du$, with $\Phi(x)=1-\operatorname{erfc}(x)$ by this definition
- [The complementary error function vanishes at infinity](<../../../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-tendsto-at-top.md>): $\Phi[(bD_{AN})^{1/2}] \to 1$ as
  $b \to \infty$, which gives the large-$b$ limit
- [Parameter derivative of a fixed-interval integral](<../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md>): the orientation integral extends to a
  continuously differentiable function of $b$ near $0$ with value $S_0$ and derivative $-S_0 \bar D$ at $b = 0$, which
  gives the small-$b$ limit

## Sources

- D. A. Yablonskiy, A. L. Sukstanskii, J. C. Leawoods, D. S. Gierada, G. L. Bretthorst, S. S. Lefrak, J. D. Cooper and M. S. Conradi, "Quantitative
                    in vivo
                    assessment of lung microstructure at the alveolar level with hyperpolarized
                    ³
                    He diffusion MRI", *Proceedings of the National Academy of Sciences* 99(5) (2002), 3111–3116, <https://doi.org/10.1073/pnas.052594699>; open-access full text of the published article, read as the PMC article page (equations as images) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC122481/>, Theory, Equation 5 (closed form with the error function) and Equation 7 (ADC tends to $\bar D$ when $bD_L, bD_T \ll 1$ and to $\min\{D_L, D_T\}$ when $bD_L, bD_T \gg 1$). The source states the regimes asymptotically; the limits $b \to 0^+$ and $b \to \infty$ and the hypothesis $D_L > D_T > 0$ (needed for $(bD_{AN})^{1/2}$ to be real) are stated here explicitly. The substitution $c = \cos\alpha$ turns the integral into $e^{-bD_T}\int_0^1 e^{-bD_{AN}c^2}\,dc$.
