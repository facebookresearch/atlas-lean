# Fitted model of helium-3 diffusion attenuation in acinar airways for a given radius-ratio function

Acinar airways are modeled as cylinders of outer radius $R$ lined by alveolar sleeves, with inner radius $r$ and
alveolar size $L$, where $0 < r < R$ and $L > 0$ (page restriction). For a single airway whose axis makes angle $\alpha$ with the diffusion
gradient, the diffusion-attenuated signal at diffusion weighting $b \ge 0$ is

$$S(b; \alpha) = S_0 \exp\bigl[-b\, D(\alpha)\bigr], \qquad D(\alpha) = D_L \cos^2\alpha + D_T \sin^2\alpha ,$$

with longitudinal and transverse diffusion coefficients $D_L$ and $D_T$ and signal $S_0 > 0$ without diffusion weighting.
For a voxel containing airways whose orientations are uniformly distributed on the sphere, the signal is the
[orientation average](anisotropic-diffusion-model-of-the-helium-3-signal-in-acinar-airways.md)

$$S(b)=\int_0^\pi S(b;\alpha)\,\frac{\sin\alpha}{2}\,d\alpha .$$

The **fitted model** prescribes the dependence on $b$ and on the geometry:

$$D_L = D_{L0}\,(1 - \beta_L\, b\, D_{L0}), \qquad D_T = D_{T0}\,(1 + \beta_T\, b\, D_{T0}),$$

$$\frac{D_{L0}}{D_0} = 1 - \left(\frac{R}{L}\right)^{1/2}\Bigl[1 - \exp\bigl(-2.5\,(1 - r/R)^{1.8}\bigr)\Bigr], \qquad \frac{D_{T0}}{D_0} = \frac{7}{16}\left(\frac{R}{L^{(2)}_{diff}}\right)^{4\,[1 - (R/L^{(2)}_{diff})^{0.7}]},$$

$$\beta_T = 0.09 \left(\frac{R}{L^{(2)}_{diff}}\right)^{0.1\,(L^{(2)}_{diff}/R)^{3/2}},$$

where $D_0 > 0$ (page restriction, as is $\Delta > 0$) is the free diffusion coefficient of helium-3 in the airspaces, $\Delta > 0$ the diffusion time, and
$L^{(1)}_{diff} = (2 D_0 \Delta)^{1/2}$ and $L^{(2)}_{diff} = (4 D_0 \Delta)^{1/2}$ the one- and two-dimensional free-diffusion
lengths. The coefficient $\beta_L$ is $\beta_L = (R/L^{(1)}_{diff})^2\, g(r/R)$, where $g:(0,1)\to(0,\infty)$ is a given function (page restriction), an
input of the model stated here: the source fits $g$ to its simulations but prints the fitted expression with two
different exponents (see Sources), so this page takes $g$ as given.

## Remarks

Background from the source, not part of the definition.

For $b > 0$ and $D_{AN} = D_L - D_T > 0$ this average equals, by the
[closed form of the orientation-averaged signal](closed-form-and-limits-of-the-orientation-averaged-helium-3-signal.md),

$$S(b) = S_0\, e^{-b D_T} \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2} \Phi\bigl[(b D_{AN})^{1/2}\bigr],$$

where $\Phi = 1 - \operatorname{erfc}$ is the error function (see the
[complementary error function](<../../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc.md>)).

The source reports an average accuracy of about 1–3% for its own Monte Carlo fit within the range
$R/L^{(1)}_{diff} < 0.7$ and $r/R > 0.4$. That numerical report concerns the source's fitted $g$, not an arbitrary input
function in the family defined here, and is not a guarantee about real lungs.

## Depends on

- [Anisotropic diffusion model of the helium-3 signal in acinar airways](anisotropic-diffusion-model-of-the-helium-3-signal-in-acinar-airways.md),
  for the orientation-average signal integral

## Proof depends on

## Sources

- A. Sukstanskii and D. Yablonskiy, "In vivo lung morphometry with hyperpolarized 3He diffusion MRI: Theoretical background", *Journal of Magnetic Resonance* 190(2) (2008), 200–210, <https://doi.org/10.1016/j.jmr.2007.10.015>; accepted author manuscript in PubMed Central (<https://pmc.ncbi.nlm.nih.gov/articles/PMC2258216/>); section and equation numbers are those of that manuscript: Introduction, Equations (1)–(4) (single-airway signal, orientation-averaged signal with the error function and $D_{AN} = D_L - D_T$, the $b$-dependence (3), the fitted geometric relations (4), the definitions of $L^{(1)}_{diff}$, $L^{(2)}_{diff}$, $R$, $r$, $L$, and the stated accuracy and validity range $R/L^{(1)}_{diff} < 0.7$, $r/R > 0.4$); the Results subsections restate the fits. The coefficient $\beta_L$ is printed as $43.5\,(R/L^{(1)}_{diff})^2 \exp[-4(1 - r/R)^{-1/2}]$ in Equation (4) and in the Results, but its factor is defined there as $g(r/R) = 43.5 \exp[-4(1 - r/R)^{1/2}]$; the sign of the exponent is unsettled by the source, so $g$ is left unspecified. The orientation-averaged formula is the earlier model of the same group, which this paper extends by the fitted relations.
