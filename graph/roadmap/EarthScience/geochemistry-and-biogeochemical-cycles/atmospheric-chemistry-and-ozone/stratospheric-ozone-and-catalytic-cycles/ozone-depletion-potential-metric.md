# Ozone Depletion Potential (ODP) and semi-empirical halogen scaling

The Ozone Depletion Potential of a gas $X$ is the steady-state global ozone response to a small sustained mass emission of $X$, divided by the response to the same mass emission of CFC-11; a semi-empirical chlorine and bromine proxy scales it with fractional halogen release, lifetime, inverse molar mass and halogen atom count.

**Definition.** For a gas $i$, let a constant emission at mass rate $e > 0$ be sustained until the atmosphere reaches steady state, and let $\Delta\Omega_i(e)$ be the resulting change of global mean total column ozone relative to the unperturbed state, counted positive for a decrease. Assume each response is differentiable at zero emission, $\Delta\Omega_i(e) = a_ie + o(e)$ as $e \to 0^{+}$, with $a_{\text{CFC-11}} > 0$. The *Ozone Depletion Potential* is

$$
\mathrm{ODP}_X = \lim_{e \to 0^{+}} \frac{\Delta\Omega_X(e)}{\Delta\Omega_{\text{CFC-11}}(e)} = \frac{a_X}{a_{\text{CFC-11}}},
$$

so $\mathrm{ODP}_{\text{CFC-11}} = 1$; with the signed convention, a gas that increases ozone has negative ODP.

**Semi-empirical halogen proxy.** Ozone loss from chlorine and bromine is taken proportional to the steady-state amount of reactive halogen that $X$ releases in the stratosphere. A unit-mass emission sustained at steady state keeps a burden proportional to $\tau_X/M_X$ moles of $X$, where $\tau_X > 0$ is its global atmospheric lifetime and $M_X > 0$ its molar mass, and the fraction $f_X \in [0, 1]$ of the halogen carried into the stratosphere (the *fractional release factor*, evaluated for both gases at a common mean age of stratospheric air and the same transport, with $f_{\text{CFC-11}} > 0$) is freed during transit. For a molecule carrying chlorine or bromine this gives the proxy

$$
\mathrm{ODP}_X^{\mathrm{Cl,Br}} = \frac{f_X}{f_{\text{CFC-11}}}\cdot\frac{\tau_X}{\tau_{\text{CFC-11}}}\cdot\frac{M_{\text{CFC-11}}}{M_X}\cdot\frac{n_{\mathrm{Cl}} + \beta\,n_{\mathrm{Br}}}{3},
$$

where $n_{\mathrm{Cl}}$ and $n_{\mathrm{Br}}$ are the numbers of chlorine and bromine atoms in one molecule of $X$, the denominator $3$ is the number of chlorine atoms in CFC-11 ($\mathrm{CCl_3F}$), and $\beta > 1$ is the bromine efficiency factor, the ozone destroyed per bromine atom relative to per chlorine atom, of order several tens because bromine reservoirs are much less stable than chlorine reservoirs.

For a molecule carrying neither chlorine nor bromine, $f_X$ is undefined and the proxy is zero by convention. The denominators $f_{\text{CFC-11}}$, $\tau_{\text{CFC-11}}$ and $M_X$ are positive, so the proxy is well defined. A short-lived compound (small $\tau_X$) or one that releases little halogen in the stratosphere (small $f_X$) has a small proxy value, which is why the hydrochlorofluorocarbons that replaced CFCs, with lifetimes of years rather than decades, have ODPs well below one. A compound without chlorine or bromine, such as a hydrofluorocarbon, has zero proxy value by that convention; its total ODP need not vanish, since its radiative and chemical effects on the stratosphere can change ozone slightly, and Hurwitz and coauthors computed small nonzero ODPs for several hydrofluorocarbons this way. The proxy assumes a common latitude and height distribution of halogen release; for very short-lived compounds the ODP depends on where and when they are emitted.

## Depends on

- [Steady-state atmospheric lifetime and harmonic sum of parallel sinks](../atmospheric-composition-and-lifetimes/steady-state-atmospheric-lifetime-and-parallel-sinks.md)
- [Catalytic odd-oxygen destruction cycles and chain length](catalytic-ozone-destruction-cycles-and-chain-length.md)

## Proof depends on

None.

## Sources

- S. Solomon, M. Mills, L. E. Heidt, W. H. Pollock, and A. F. Tuck, On the evaluation of ozone depletion potentials, J. Geophys. Res. 97 (1992), 825–842, [DOI:10.1029/91JD02613](https://doi.org/10.1029/91JD02613)
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 5.10
- M. M. Hurwitz et al., Ozone depletion by hydrofluorocarbons, Geophys. Res. Lett. 42 (2015), 8686–8692, [DOI:10.1002/2015GL065856](https://doi.org/10.1002/2015GL065856)
