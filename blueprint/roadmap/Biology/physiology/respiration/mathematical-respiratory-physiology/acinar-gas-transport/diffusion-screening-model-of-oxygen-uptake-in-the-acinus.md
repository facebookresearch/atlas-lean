# Diffusion-screening model of oxygen uptake in the acinus

In the acinar airways, where oxygen moves by diffusion in quasi-static air, the oxygen concentration $C$ in the air space
$\Omega \subset \mathbb R^d$ ($d = 3$ for a real acinus, $d = 2$ for planar model acini), a bounded domain with piecewise
smooth boundary (page restriction), is stationary and harmonic,

$$\Delta C = 0 \quad \text{in } \Omega,$$

with $C = C_0 > 0$ at the diffusion source (the entrance of the diffusive region) and, on the alveolar exchange surface
$\Gamma$, the absorbing boundary condition

$$\frac{\partial C}{\partial n} = \frac{C}{\Lambda},$$

where $\Lambda = D_{O_2,air} / W_{O_2}$ is the **unscreened perimeter length**, $D_{O_2,air} > 0$ the diffusivity of oxygen in
air and $W_{O_2} = \beta D_{O_2,water} / \tau > 0$ the membrane permeability, with $\beta > 0$ the solubility of oxygen in water,
$D_{O_2,water} > 0$ its diffusivity in the membrane and $\tau > 0$ the membrane thickness. Here $n$ is the unit normal at
$\Gamma$ pointing into the air space. This orientation follows from the source's flux convention: the oxygen flux
density in the air is $-D_{O_2,air} \nabla C$ (Fick's law), the flux per unit area from the air into the membrane is
therefore $-D_{O_2,air}\, \partial C/\partial \nu$ with $\nu = -n$ the normal pointing from the air into the membrane,
and equating it with the membrane flux $W_{O_2} C$ per unit area stated in the source gives
$D_{O_2,air}\, \partial C/\partial n = W_{O_2} C$, which is the printed condition. The
**conductance** $Y(\Lambda)$ is the total flux through $\Gamma$ divided by $C_0$. For a planar acinus ($d = 2$) whose
exchange boundary has length $L_p > 0$, the **acinus efficiency** is

$$\eta(\Lambda) = \frac{Y(\Lambda)}{W_{O_2}\, L_p},$$

the fraction of the exchange boundary that effectively works. For a real acinus the source compares $\Lambda$ with the
mean perimeter $S/L$ of plane sections of an exchange surface of area $S$ and diameter $L$. For an airway generation $Z$ with mean air velocity $U(Z)$,
mean acinar duct length $\lambda > 0$ and last generation $Z_{max} \ge Z$, the **acinus Péclet number** is

$$P_a = \frac{U(Z)\,(Z_{max} - Z)\,\lambda}{D_{O_2,air}},$$

and the transition from convective to diffusive transport is placed where $P_a = 1$.

## Depends on

## Proof depends on

## Sources

- B. Sapoval, M. Filoche and E. R. Weibel, "Smaller is better—but not too small: A physical scale for the design of the mammalian pulmonary acinus", *Proceedings of the National Academy of Sciences* 99(16) (2002), 10411–10416, <https://doi.org/10.1073/pnas.122352499>; open-access full text of the published article, read as the PMC article page (equations as images) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC124928/>, sections "The Phenomenon of Diffusion Screening in Acinar Airways" (Laplace equation, Equation 1; permeability $W_{O_2}$ and the flux $C\,S\,W_{O_2}$ across a flat membrane; $\Lambda = D_{O_2,air}/W_{O_2} = D_{O_2,air}\tau/(\beta D_{O_2,water})$, Equation 2), "Acinus Efficiency and Its Consequence" (boundary condition $\partial C/\partial n = C/\Lambda$, conductance $Y(\Lambda) = W\, L_p\, \eta(\Lambda)$ with $\eta \le 1$) and "The Acinus Peclet Number" (definition of $P_a$ and the transition at $P_a = 1$). Equations were read from the page images. The source does not state the orientation of $n$; with Fick's law and the stated membrane flux $C\, S\, W_{O_2}$ (that is, $W_{O_2} C$ per unit area), the printed condition holds exactly when $n$ points into the air space, as derived in the statement; with the opposite orientation the printed sign would make the boundary a source. The source's results on $\eta$ for its Hilbert-curve model acini (a power law of exponent about $0.6$ for small $\Lambda/L_p$, smaller acini being more efficient) and its estimates $\Lambda \approx 20$–$30$ cm and of the transition generations at rest and in exercise are numerical and are not stated as results here.
