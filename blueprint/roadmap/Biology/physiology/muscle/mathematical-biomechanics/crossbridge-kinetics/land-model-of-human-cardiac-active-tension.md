# Land model of human cardiac active tension

The **Land model** is a system of ordinary differential equations for the active tension of a human cardiomyocyte. It
is driven by the intracellular calcium concentration `$[\mathrm{Ca}^{2+}]_i(t)$` and by the cell stretch `$\lambda(t)$`
relative to resting length. Its states are:

- the fraction `$\mathrm{CaTRPN} \in (0, 1]$` of troponin C units with calcium bound;
- the fraction `$B$` of blocked myosin binding sites;
- the fractions `$W$` and `$S$` of crossbridges in the pre-powerstroke and post-powerstroke states;
- the mean distortions `$\zeta_w$` and `$\zeta_s$` of the crossbridges in those two states.

On this page the inputs are a differentiable stretch `$\lambda(t) > 0$` and a calcium concentration
`$[\mathrm{Ca}^{2+}]_i(t) \ge 0$`; the exponent `$n_{\mathrm{TRPN}}$` is positive, the exponent `$n_{\mathrm{Tm}}$`, the rates and the
coefficients `$A_w$`, `$A_s$`, `$c_w$`, `$c_s$`, `$\gamma_w$`, `$\gamma_s$`, `$\beta_0$`, `$\beta_1$` and `$T_{\mathrm{ref}}$` are real parameters,
and `$r_s > 0$`; and the system is considered only where `$[\mathrm{Ca}^{2+}]_{T50}(t) > 0$` and
`$\mathrm{CaTRPN} \in (0, 1]$`.

The formal definition consists of a dynamic relation evaluated at a supplied real time `$t$` and a steady-state duty-ratio calibration relation. The input inequalities, stretch differentiability, and differential equations in the dynamic relation are conditions at that time. Differentiability and each differential equation are expressed using `HasDerivAt`; the powers have real exponents.

The unblocked fraction without bound crossbridges is `$U = (1 - B) - S - W$`. Thin-filament activation follows

$$\frac{d\,\mathrm{CaTRPN}}{dt} = k_{\mathrm{TRPN}} \Bigl( \Bigl( \frac{[\mathrm{Ca}^{2+}]_i}{[\mathrm{Ca}^{2+}]_{T50}} \Bigr)^{n_{\mathrm{TRPN}}} (1 - \mathrm{CaTRPN}) - \mathrm{CaTRPN} \Bigr), \qquad \frac{dB}{dt} = k_b \, \mathrm{CaTRPN}^{-n_{\mathrm{Tm}}/2} \, U - k_u \, \mathrm{CaTRPN}^{n_{\mathrm{Tm}}/2} \, B .$$

The crossbridge cycle with distortion decay is

$$\frac{dW}{dt} = k_{uw} U - k_{wu} W - k_{ws} W - \gamma_{wu} W, \qquad \frac{dS}{dt} = k_{ws} W - k_{su} S - \gamma_{su} S,$$

$$\frac{d\zeta_w}{dt} = A_w \frac{d\lambda}{dt} - c_w \zeta_w, \qquad \frac{d\zeta_s}{dt} = A_s \frac{d\lambda}{dt} - c_s \zeta_s .$$

Its distortion-dependent unbinding rates are `$\gamma_{wu} = \gamma_w |\zeta_w|$` and

$$\gamma_{su} = \begin{cases} \gamma_s (-\zeta_s - 1), & \zeta_s + 1 < 0, \\ \gamma_s \zeta_s, & \zeta_s + 1 > 1, \\ 0, & \zeta_s + 1 \in [0, 1]. \end{cases}$$

Length dependence enters through the calcium sensitivity
`$[\mathrm{Ca}^{2+}]_{T50} = [\mathrm{Ca}^{2+}]_{T50}^{\mathrm{ref}} + \beta_1 (\min(\lambda, 1.2) - 1)$` and through the factor

$$h(\lambda) = \max\bigl( 0, h'(\min(\lambda, 1.2)) \bigr), \qquad h'(\lambda) = 1 + \beta_0 \bigl( \lambda + \min(\lambda, 0.87) - 1.87 \bigr).$$

Here `$h'$` names an auxiliary function, not a derivative.

The active tension is

$$T_a = h(\lambda) \, \frac{T_{\mathrm{ref}}}{r_s} \bigl( (\zeta_s + 1) S + \zeta_w W \bigr),$$

where `$T_{\mathrm{ref}}$` is the maximal active tension at resting length and `$r_s$` is the steady-state duty ratio,
`$S / (U + W + S)$` at a steady state with `$U + W + S > 0$`.

The calibration relation is evaluated on supplied fixed stretch, calcium, and state values satisfying the same admissibility conditions. A steady state means that all six right-hand sides vanish with `$\frac{d\lambda}{dt} = 0$`. This relation requires `$U + W + S > 0$` and `$r_s = S / (U + W + S)$`; the dynamic relation does not impose that identity. The definition asserts neither the existence of a trajectory nor the existence of a calibration steady state.

## Sources

- S. Land, S. J. Park-Holohan, N. P. Smith, C. G. dos Remedios, J. C. Kentish and S. A. Niederer, "A model of cardiac contraction based on novel measurements of tension development in human cardiomyocytes", *Journal of Molecular and Cellular Cardiology* 106 (2017), 68–83, <https://doi.org/10.1016/j.yjmcc.2017.03.008>, cited from the authors' accepted manuscript (King's College London Research Portal, peer-reviewed version), whose numbering is used here. The page uses Section 3.2:
    - 3.2.1: equations (9)–(10);
    - 3.2.2: equations (11)–(17) and the duty ratio (20);
    - 3.2.3: equations (29)–(32), with $T_{\mathrm{ref}}$ the maximal active tension at resting length.

    The source caps $\mathrm{CaTRPN}^{-n_{\mathrm{Tm}}/2}$ at 100 for numerical stability; that implementation detail is not part of the model stated here.

    This page treats the rate constants as parameters and does not state the source's parametrization (23)–(28) of $k_{wu}$, $k_{su}$, $k_b$, $A_w = A_s$, $c_w$ and $c_s$. Fitted parameter values are not stated.
