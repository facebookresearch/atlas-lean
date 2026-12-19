# CO2 fertilization beta-factor and Michaelis–Menten terrestrial uptake

Two phenomenological curves give terrestrial NPP as a function of atmospheric $\mathrm{CO_2}$ concentration $C$: the logarithmic law $\mathrm{NPP}_0(1+\beta\ln(C/C_0))$ and a saturating Michaelis–Menten law with offset $\Gamma_\ast$; both are strictly increasing and concave, and at $C_0>\Gamma_\ast$ the logarithmic curve can be matched to the other in value and slope.

**Definition.** Let $C$ be the atmospheric $\mathrm{CO_2}$ mole fraction (ppm) and $C_0>0$ a reference value. Both curves are phenomenological descriptions of the aggregate response of production to $\mathrm{CO_2}$, not consequences of leaf biochemistry.

1. The logarithmic (beta-factor) model with baseline $\mathrm{NPP}_0>0$ at $C_0$ and fertilization factor $\beta>0$ is $\mathrm{NPP}_{\log}(C)=\mathrm{NPP}_0\bigl(1+\beta\ln(C/C_0)\bigr)$ on the domain $C>C_0e^{-1/\beta}$, where it is positive.
2. The Michaelis–Menten model with offset $\Gamma_\ast\ge0$, half-saturation constant $K_m>0$ and asymptotic production $\mathrm{NPP}_{\max}>0$ is $\mathrm{NPP}_{\mathrm{MM}}(C)=v(C-\Gamma_\ast)$ on $C>\Gamma_\ast$, where $v(s)=\mathrm{NPP}_{\max}s/(K_m+s)$ is the Michaelis–Menten rate law with $V_{\max}=\mathrm{NPP}_{\max}$ and $K_M=K_m$.

The local beta factor of a positive differentiable model at $C_0$ is $\beta(C_0)=C_0\,\mathrm{NPP}'(C_0)/\mathrm{NPP}(C_0)$, the fractional increase of NPP per unit increase of $\ln C$. On their domains,

$$
\mathrm{NPP}_{\log}'=\frac{\beta\,\mathrm{NPP}_0}{C}>0,\qquad \mathrm{NPP}_{\log}''=-\frac{\beta\,\mathrm{NPP}_0}{C^2}<0,
$$

$$
\mathrm{NPP}_{\mathrm{MM}}'=\frac{\mathrm{NPP}_{\max}K_m}{(K_m+C-\Gamma_\ast)^2}>0,\qquad \mathrm{NPP}_{\mathrm{MM}}''=-\frac{2\,\mathrm{NPP}_{\max}K_m}{(K_m+C-\Gamma_\ast)^3}<0 .
$$

The logarithmic model has local beta factor $\beta/(1+\beta\ln(C/C_0))$, equal to $\beta$ at $C_0$, and is unbounded above. The Michaelis–Menten model stays below $\mathrm{NPP}_{\max}$ and has local beta factor

$$
\beta_{\mathrm{MM}}(C_0)=\frac{C_0K_m}{(C_0-\Gamma_\ast)(K_m+C_0-\Gamma_\ast)}\qquad(C_0>\Gamma_\ast).
$$

Hence, for $C_0>\Gamma_\ast$, the logarithmic model with the particular choices $\beta=\beta_{\mathrm{MM}}(C_0)$ and $\mathrm{NPP}_0=\mathrm{NPP}_{\mathrm{MM}}(C_0)$ matches the Michaelis–Menten model in value and slope at $C_0$. This dimensionless $\beta$ differs from the land carbon–concentration sensitivity of the linear feedback decomposition, which has units of carbon per ppm.

## Depends on

- [Terrestrial vegetation–soil carbon pools and Q10 respiration warming loss](terrestrial-gpp-npp-and-soil-carbon-residence-time.md)
- [Friedlingstein linear climate–carbon feedback decomposition and gain](../../carbon-cycle-feedbacks-and-impulse-response/friedlingstein-climate-carbon-feedback-gain.md)
- [Michaelis–Menten rate law](../../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Michaelis–Menten rate is strictly increasing](../../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate-strict-mono.md)
- [Michaelis–Menten rate stays below its maximum](../../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate-lt.md)

## Proof depends on

- [Michaelis–Menten rate is strictly increasing](../../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate-strict-mono.md)
- [Michaelis–Menten rate stays below its maximum](../../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate-lt.md)

## Expansion

The derivatives and their signs follow from explicit differentiation. At the level of functions, strict monotonicity of $\mathrm{NPP}_{\mathrm{MM}}$ and the bound below $\mathrm{NPP}_{\max}$ are the linked monotonicity and upper-bound results for the rate law $v$ at $s=C-\Gamma_\ast>0$. For the Michaelis–Menten model, $\ln\mathrm{NPP}_{\mathrm{MM}}=\ln\mathrm{NPP}_{\max}+\ln(C-\Gamma_\ast)-\ln(K_m+C-\Gamma_\ast)$, whose derivative is $K_m/\bigl((C-\Gamma_\ast)(K_m+C-\Gamma_\ast)\bigr)$; multiplying by $C_0$ gives $\beta_{\mathrm{MM}}$. The matched logarithmic model has value $\mathrm{NPP}_{\mathrm{MM}}(C_0)$ and slope $\beta_{\mathrm{MM}}(C_0)\,\mathrm{NPP}_{\mathrm{MM}}(C_0)/C_0=\mathrm{NPP}_{\mathrm{MM}}'(C_0)$ at $C_0$.

## Sources

- R. B. Bacastow and C. D. Keeling, Atmospheric carbon dioxide and radiocarbon in the natural carbon cycle: II. Changes from A.D. 1700 to 2070 as deduced from a geochemical model, in Carbon and the Biosphere, USAEC (1973), 86–135
- G. Bonan, Ecological Climatology: Concepts and Applications, 3rd ed., Cambridge University Press (2015), Sections 16.6 and 20.4, [DOI:10.1017/CBO9781107339200](https://doi.org/10.1017/CBO9781107339200)
