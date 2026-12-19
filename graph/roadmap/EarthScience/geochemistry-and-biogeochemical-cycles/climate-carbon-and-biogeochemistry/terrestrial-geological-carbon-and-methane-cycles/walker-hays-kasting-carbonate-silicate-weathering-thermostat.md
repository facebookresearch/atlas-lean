# Walker–Hays–Kasting carbonate–silicate weathering thermostat

In a simplified balance of constant volcanic outgassing $V>0$ against silicate weathering $W$ that rises with temperature and, for $\beta>0$, also directly with $p\mathrm{CO_2}$, there is a unique globally stable $p\mathrm{CO_2}$; equilibrium temperature then follows a solar warming only by the fraction $\beta T_e/(\beta T_e+\Gamma)<1$.

Let $p>0$ be the atmospheric $\mathrm{CO_2}$ partial pressure, with reference value $p_0>0$, and model the long-term carbon balance of the atmosphere–ocean system by

$$
\dot p=\kappa\bigl(V-W(p)\bigr),
$$

where $\kappa>0$ converts a carbon flux into a rate of change of $p$ (the exogenic carbon being taken proportional to $p$ on these timescales), $V>0$ is the constant volcanic and metamorphic outgassing and $W$ is the $\mathrm{CO_2}$ consumption by silicate weathering followed by carbonate burial. Assume that surface temperature depends logarithmically on $p$,

$$
T(p)=T_L+\Gamma\ln(p/p_0),
$$

with $\Gamma>0$ the warming per unit increase of $\ln p$ and $T_L$ the temperature at $p=p_0$, a strictly increasing function of solar luminosity, and that weathering follows

$$
W(p)=W_0\Bigl(\frac{p}{p_0}\Bigr)^{\beta}\exp\Bigl(\frac{T(p)-T_0}{T_e}\Bigr),\qquad W_0>0,\quad \beta\ge0,\quad T_e>0 .
$$

At fixed temperature weathering grows with $p$ when $\beta>0$ and is independent of $p$ when $\beta=0$; through the temperature law, $W$ increases strictly with $p$ in both cases.

**Theorem.** Put $\gamma=\beta+\Gamma/T_e>0$. (1) $W(p)=W_0e^{(T_L-T_0)/T_e}(p/p_0)^{\gamma}$ is continuous and strictly increasing from $0$ to $\infty$ on $(0,\infty)$, so there is exactly one equilibrium,

$$
p^{\ast}=p_0\Bigl(\frac{V}{W_0}\Bigr)^{1/\gamma}\exp\Bigl(-\frac{T_L-T_0}{\gamma T_e}\Bigr).
$$

(2) Every solution with $p(0)>0$ converges monotonically to $p^{\ast}$, and the linearized relaxation time is $p^{\ast}/(\kappa\gamma V)$. (3) The equilibrium temperature $T^{\ast}=T(p^{\ast})$ is

$$
T^{\ast}=\frac{\beta T_e}{\beta T_e+\Gamma}\,T_L+\frac{\Gamma}{\beta T_e+\Gamma}\Bigl(T_0+T_e\ln\frac{V}{W_0}\Bigr),
$$

so $\partial T^{\ast}/\partial T_L=\beta T_e/(\beta T_e+\Gamma)\in[0,1)$: a luminosity change that would change temperature by $\delta T_L$ at fixed $p$ changes the equilibrium temperature by a strictly smaller amount, and not at all when $\beta=0$. The exact damping fraction is a consequence of this simplified balance together with the assumed logarithmic temperature law; it is the qualitative mechanism by which the Walker–Hays–Kasting feedback buffers the faint young Sun, not a number taken from that work.

## Depends on

- [Logarithmic CO2 radiative forcing from exponential absorption band wings](../../../atmosphere-and-climate/radiative-convective-equilibrium/exponential-band-wing-logarithmic-co2-forcing.md)

## Proof depends on

None.

## Expansion

Substituting $T(p)$ gives the power law for $W$ with exponent $\gamma>0$, hence strict monotonicity, the limits and the unique root of $W=V$. On $(0,p^{\ast})$ the right side $\kappa(V-W)$ is positive and on $(p^{\ast},\infty)$ negative, so solutions are monotone, stay between their initial value and $p^{\ast}$, and converge to $p^{\ast}$. The linearization has rate $\kappa W'(p^{\ast})=\kappa\gamma W(p^{\ast})/p^{\ast}=\kappa\gamma V/p^{\ast}$. Finally $T^{\ast}=T_L+(\Gamma/\gamma)\bigl(\ln(V/W_0)-(T_L-T_0)/T_e\bigr)$ and $\Gamma/\gamma=\Gamma T_e/(\beta T_e+\Gamma)$.

## Sources

- J. C. G. Walker, P. B. Hays, and J. F. Kasting, A negative feedback mechanism for the long-term stabilization of Earth's surface temperature, J. Geophys. Res. 86 (1981), 9776–9782, [DOI:10.1029/JC086iC10p09776](https://doi.org/10.1029/JC086iC10p09776)
- R. A. Berner, The Phanerozoic Carbon Cycle: CO2 and O2, Oxford University Press (2004), Chapter 2, [DOI:10.1093/oso/9780195173338.001.0001](https://doi.org/10.1093/oso/9780195173338.001.0001)
