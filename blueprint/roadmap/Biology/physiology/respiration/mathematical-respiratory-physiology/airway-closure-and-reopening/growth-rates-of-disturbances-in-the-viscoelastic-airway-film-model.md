# Linear growth rate of disturbances in the viscoelastic airway film model

Let $We > 0$ (the Weissenberg number), $\mu_s \in [0, 1]$ (the solvent viscosity fraction; both ranges are page restrictions)
and $\lambda_2 = We\, \mu_s$ (the retardation parameter), so that $\lambda_2 > 0$ exactly when $\mu_s > 0$, and for a wave number $k > 0$ write $s(k) = k^2 (1 - k^2)$. Consider the dispersion relation

$$3\lambda_2\, g^2 + \bigl(3 - s(k)\, We\bigr)\, g - s(k) = 0$$

for the growth rate $g$ of a normal-mode disturbance $R = 1 + \varepsilon\,(A e^{g t + i k z} - 1)$ of the interface,
linearized as the film-thickness parameter $\varepsilon \to 0$. For $\mu_s > 0$ the **linear growth rate** is its root

$$g(k) = \frac{1}{6\lambda_2}\Bigl(-\bigl(3 - s(k)\, We\bigr) + \sqrt{\bigl(3 - s(k)\, We\bigr)^2 + 12 \lambda_2\, s(k)}\Bigr),$$

defined at every $k > 0$ where the quantity under the root is nonnegative (page restriction). For the Maxwell model,
$\mu_s = 0$ and hence $\lambda_2 = 0$, the linear growth rate is

$$g(k) = \frac{s(k)}{3 - We\, s(k)},$$

defined at every $k > 0$ with $3 - We\, s(k) \ne 0$ (page restriction).

## Remarks

Background from the source, not part of the definition. The source derives the dispersion relation from its
lubrication equations for a thin Jeffreys viscoelastic liquid layer lining a rigid tube around a passive air core.

## Depends on

## Proof depends on

## Sources

- D. Halpern, H. Fujioka and J. B. Grotberg, "The effect of viscoelasticity on the stability of a pulmonary airway liquid layer", *Physics of Fluids* 22(1) (2010), 011901, <https://doi.org/10.1063/1.3294573>; published version (PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC2821416/>), Section 2 (governing equations, Oldroyd-B layer in a rigid tube with passive air core), Section 3B (Jeffreys-model lubrication equations (24)–(34) for arbitrary $We$, $\lambda_2 = We\,\mu_s$) and Section 4 (normal mode (35), linearization as $\varepsilon \to 0$, the quadratic (36), "Solving the above equation for the unstable root yields" (37) "for $\lambda_2 \ne 0$", and the Maxwell case (38) for $\lambda_2 = 0$). The source's statements on the range of unstable wave numbers, the wave number of maximal growth and the Maxwell singularity are read off its formulas and figures and are not stated here. The source writes $\mu_r$ once in Equation (8) and once in the text for the quantity it elsewhere calls $\mu_s$; only $\mu_s$ enters here.
