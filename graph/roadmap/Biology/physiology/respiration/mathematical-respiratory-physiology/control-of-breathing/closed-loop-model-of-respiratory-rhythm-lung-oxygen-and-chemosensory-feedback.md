# Closed-loop model of respiratory rhythm, lung oxygen and chemosensory feedback

A single bursting pacemaker unit of the pre-Bötzinger complex drives the lungs, and arterial oxygen feeds back on its
excitatory drive. All the equations below hold on the states with $vol_L > 0$ and $Pa_{O_2} > 0$ (a page restriction, needed for the equations to be defined). The central pattern generator has membrane potential $V$ and gating variables $n$, $h$:

$$C \frac{dV}{dt} = -I_K - I_{NaP} - I_{Na} - I_L - I_{tonic}, \qquad \frac{dn}{dt} = \frac{n_\infty(V) - n}{\tau_n(V)}, \qquad \frac{dh}{dt} = \frac{h_\infty(V) - h}{\tau_h(V)},$$

$$I_K = g_K n^4 (V - E_K), \quad I_{NaP} = g_{NaP}\, p_\infty(V)\, h\, (V - E_{Na}), \quad I_{Na} = g_{Na}\, m_\infty^3(V)(1 - n)(V - E_{Na}), \quad I_L = g_L (V - E_L), \quad I_{tonic} = g_{tonic}(V - E_{tonic}),$$

with $x_\infty(V) = 1/(1 + \exp[(V - \theta_x)/\sigma_x])$ for $x \in \{n, h, p, m\}$ and
$\tau_x(V) = \bar\tau_x / \cosh[(V - \theta_x)/(2\sigma_x)]$ for $x \in \{n, h\}$, with slopes $\sigma_x \ne 0$ and
$\bar\tau_x > 0$ (page restriction, needed for the displayed formulas to be defined; not a statement of the source). A motor unit $\alpha$ and the lung volume
$vol_L$ follow

$$\frac{d\alpha}{dt} = r_a [T](1 - \alpha) - r_d \alpha, \qquad [T] = \frac{T_{max}}{1 + \exp[-(V - V_T)/K_p]}, \qquad \frac{d}{dt} vol_L = E_1 \alpha - E_2 (vol_L - vol_0).$$

The alveolar and arterial oxygen partial pressures $PA_{O_2}$ and $Pa_{O_2}$ satisfy

$$\frac{d}{dt} PA_{O_2} = \frac{P_{ext}O_2 - PA_{O_2}}{vol_L}\Bigl[\frac{d}{dt} vol_L\Bigr]_+ - \frac{PA_{O_2} - Pa_{O_2}}{\tau_{LB}}, \qquad \frac{d}{dt} Pa_{O_2} = \frac{J_{LB} - J_{BT}}{\zeta\bigl(\beta_{O_2} + \eta\, \partial Sa_{O_2}/\partial Pa_{O_2}\bigr)},$$

where $[x]_+ = \max(x, 0)$, the fluxes from lung to blood and from blood to tissues are

$$J_{LB} = \frac{PA_{O_2} - Pa_{O_2}}{\tau_{LB}} \cdot \frac{vol_L}{R\, T_{body}}, \qquad J_{BT} = M \zeta\, \bigl(\beta_{O_2}\, Pa_{O_2} + \eta\, Sa_{O_2}\bigr),$$

and hemoglobin saturation is $Sa_{O_2} = Pa_{O_2}^c / (Pa_{O_2}^c + K^c)$ with $K, c > 0$, a
[Hill response](<../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md>) in the arterial oxygen pressure (compare the
[oxygen–hemoglobin dissociation curve](<../../oxygen-hemoglobin-dissociation-curve.md>)); the flux $J_{BT}$ is proportional to the dissolved plus
bound oxygen, of the same form as the [oxygen content of blood](<../../oxygen-content-of-blood.md>), with the model's own constants. The chemosensory feedback closes
the loop through

$$g_{tonic} = \phi\,\Bigl[1 - \tanh\Bigl(\frac{Pa_{O_2} - \theta_g}{\sigma_g}\Bigr)\Bigr].$$

Here $C$, the conductances, $r_a$, $r_d$, $T_{max}$, $K_p$, $E_1$, $E_2$, $vol_0$, $\tau_{LB}$, $\zeta$, $\eta$,
$\beta_{O_2}$, $M$, $\phi$, $\sigma_g$ and the gas constant $R$ and body temperature $T_{body}$ are positive constants (page restriction; the source gives positive values),
$P_{ext}O_2$ is the inspired oxygen partial pressure, and $M$ is the metabolic oxygen demand.

## Expansion

Statement prerequisites:

- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md), for hemoglobin saturation with positive pressure, half-saturation constant and exponent

## Sources

- C. O. Diekman, P. J. Thomas and C. G. Wilson, "Eupnea, tachypnea, and autoresuscitation in a closed-loop respiratory control model", *Journal of Neurophysiology* 118(4) (2017), 2194–2215, <https://doi.org/10.1152/jn.00170.2017>; published version (PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC5626889/>), Methods, "Model Equations", Equations (1)–(22) (the pacemaker equations of the Butera–Rinzel–Smith model with the tonic current, the motor unit and transmitter release, lung volume, alveolar oxygen with mixing only during expansion, blood oxygen with the fluxes $J_{LB}$ and $J_{BT}$, Hill-type saturation and its derivative, the conversion factors $\zeta$ and $\eta$, and the chemosensory conductance $g_{tonic}$). The pacemaker is the earlier Butera–Rinzel–Smith model and the loop structure follows the authors' earlier closed-loop model; the source states that its blood-oxygen component is substantially revised to conserve mass, which together with the analysis of eupnea, tachypnea and autoresuscitation is the paper's contribution. The temperature in (16) is written $T$ in the source; it is renamed $T_{body}$ here to avoid a clash with the transmitter concentration $[T]$. Parameter values, including a printed $\sigma_h = -48$ mV that duplicates the symbol $\sigma_h$, are not restated.
