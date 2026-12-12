# Small-b apparent diffusion coefficient of the acinar airway model

In the [fitted model of helium-3 diffusion attenuation in acinar airways for a given radius-ratio function](fitted-model-of-helium-3-diffusion-attenuation-in-acinar-airways.md),
let the voxel signal be the average of $S(b; \alpha) = S_0 \exp[-b(D_L \cos^2\alpha + D_T \sin^2\alpha)]$ over airway
orientations uniformly distributed on the sphere, with $D_L = D_{L0}(1 - \beta_L b D_{L0})$ and
$D_T = D_{T0}(1 + \beta_T b D_{T0})$ for real constants $D_{L0}, D_{T0}, \beta_L, \beta_T$. Then the apparent diffusion
coefficient in the limit of small diffusion weighting is

$$\mathrm{ADC} = \lim_{b \to 0^+} \left(-\frac{1}{b} \ln\frac{S(b)}{S_0}\right) = \frac13\,\bigl(D_{L0} + 2 D_{T0}\bigr).$$

Through the fitted relations for $D_{L0}$ and $D_{T0}$, the source notes, this apparent diffusion coefficient depends on
the diffusion time $\Delta$.

## Depends on

- [Fitted model of helium-3 diffusion attenuation in acinar airways for a given radius-ratio function](fitted-model-of-helium-3-diffusion-attenuation-in-acinar-airways.md),
  for the signal model

## Proof depends on

- [Parameter derivative of a fixed-interval integral](<../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md>), for the small-b limit of the orientation integral

## Expansion

The source states the relation in the limit of small $b$-values for its model, with the orientation average of the
earlier model of the same group.

## Sources

- A. Sukstanskii and D. Yablonskiy, "In vivo lung morphometry with hyperpolarized 3He diffusion MRI: Theoretical background", *Journal of Magnetic Resonance* 190(2) (2008), 200–210, <https://doi.org/10.1016/j.jmr.2007.10.015>; accepted author manuscript in PubMed Central (<https://pmc.ncbi.nlm.nih.gov/articles/PMC2258216/>); section and equation numbers are those of that manuscript: Discussion, Equation (21) (in the limit of small $b$-values, $\mathrm{ADC} = \frac13(D_{L0} + 2D_{T0})$) with Equations (1)–(3), and the sentence after it, "Equations (4) predict the dependence of ADC on the diffusion time $\Delta$ via the parameter $D_{T0}$".
