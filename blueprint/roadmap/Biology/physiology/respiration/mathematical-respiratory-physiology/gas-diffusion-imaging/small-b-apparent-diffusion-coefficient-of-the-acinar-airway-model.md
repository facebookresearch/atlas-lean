# Small-b apparent diffusion coefficient of the acinar airway model

In the [fitted model of helium-3 diffusion attenuation in acinar airways](fitted-model-of-helium-3-diffusion-attenuation-in-acinar-airways.md),
let the voxel signal be the average of $S(b; \alpha) = S_0 \exp[-b(D_L \cos^2\alpha + D_T \sin^2\alpha)]$ over airway
orientations uniformly distributed on the sphere, with $D_L = D_{L0}(1 - \beta_L b D_{L0})$ and
$D_T = D_{T0}(1 + \beta_T b D_{T0})$ for real constants $D_{L0}, D_{T0}, \beta_L, \beta_T$. Then the apparent diffusion
coefficient in the limit of small diffusion weighting is

$$\mathrm{ADC} = \lim_{b \to 0^+} \left(-\frac{1}{b} \ln\frac{S(b)}{S_0}\right) = \frac13\,\bigl(D_{L0} + 2 D_{T0}\bigr).$$

The limit uses only the orientation average and the values $D_L(0) = D_{L0}$, $D_T(0) = D_{T0}$; through the fitted
relations for $D_{L0}$ and $D_{T0}$ it makes the model's apparent diffusion coefficient depend on the diffusion time
$\Delta$.

## Depends on

- [Fitted model of helium-3 diffusion attenuation in acinar airways](fitted-model-of-helium-3-diffusion-attenuation-in-acinar-airways.md),
  for the signal model

## Proof depends on

- [Parameter derivative of a fixed-interval integral](<../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md>): with $D_L(b)$ and $D_T(b)$ affine in $b$, the
  orientation integral is a continuously differentiable function of $b$ near $0$, with value $S_0$ and derivative
  $-S_0\bigl(\tfrac13 D_{L0} + \tfrac23 D_{T0}\bigr)$ at $b = 0$

## Sources

- A. Sukstanskii and D. Yablonskiy, "In vivo lung morphometry with hyperpolarized 3He diffusion MRI: Theoretical background", *Journal of Magnetic Resonance* 190(2) (2008), 200–210, <https://doi.org/10.1016/j.jmr.2007.10.015>; PubMed Central author manuscript, read as the PMC article page with MathML read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2258216/>, Discussion, Equation (21) (in the limit of small $b$-values, $\mathrm{ADC} = \frac13(D_{L0} + 2D_{T0})$) with Equations (1) and (3). The source states the relation for its model; the limit definition of the ADC and the uniform orientation average are stated here explicitly. The average of $\cos^2\alpha$ over the sphere is $1/3$.
