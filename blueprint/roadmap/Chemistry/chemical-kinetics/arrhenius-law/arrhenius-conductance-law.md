# Arrhenius conductance law

The Arrhenius conductance of a single thermally activated channel is $G(T)=G_0\exp[-E_a/(k_BT)]$, a model fitted to measured conductance on a stated temperature window.

The Arrhenius conductance is the function

$$
G(T) = G_0\exp\!\left(-\frac{E_a}{k_BT}\right),
$$

defined for all real prefactor $G_0$, activation energy per carrier $E_a$, Boltzmann constant $k_B$ and temperature
$T$, with the exponent read as $0$ where $k_BT = 0$, so that $G = G_0$ there. Its physical use takes a constant
prefactor $G_0 > 0$ (units of conductance), a constant $E_a$ and $k_B > 0$, on a stated window $T \in [T_1, T_2]$ with
$0 < T_1 \le T_2$ (a molar activation energy uses $R$ in place of $k_B$); the formula itself imposes none of these
restrictions, and its values at $T = 0$ or as $T \to \infty$ are properties of the formula, not predictions of a fit
on the window.

## Remarks

Use the same conductance unit (for example, S) for $G$ and $G_0$, kelvins for $T$, and the same energy unit for $E_a$ and $k_B T$. The ratio $G/G_0$ is dimensionless. In the following coordinate identities, $\ln G$ and $\ln G_0$ abbreviate logarithms of their numerical values in that common conductance unit; the unit cancels in the log ratio. The following are properties of the formula. Statements about readings apply only on the window where the readings agree with it:

- for $G_0 > 0$ it is [positive](arrhenius-conductance-pos.md) and its logarithm is
  [affine in $1/T$](log-arrhenius-conductance.md), $\ln G = \ln G_0 - (E_a/k_B)(1/T)$;
- readings $G(T)$ on $[T_1, T_2]$ follow the law with prefactor $G_0 > 0$ exactly when they are positive and
  [satisfy $\ln(G(T)/G_0) = -(E_a/k_B)(1/T)$](eq-on-iff-pos-and-log-ratio.md) there; for $0<T_1<T_2$, the logarithm of the numerical reading at $1/u$ then
  has [derivative $-E_a/k_B$ in $u = 1/T$](has-deriv-within-at-log-inv-of-eq-on.md) on $[1/T_2, 1/T_1]$, and for
  $G_0, k_B > 0$ the law's values at two distinct positive temperatures
  [recover $E_a$](recover-activation-energy.md) from the secant slope in $1/T$;
- for $G_0, k_B > 0$, on positive temperatures the conductance [increases strictly with $T$ when $E_a > 0$](arrhenius-conductance-strict-mono-on.md),
  is [constant when $E_a = 0$](arrhenius-conductance-zero-energy.md) and
  [decreases strictly when $E_a < 0$](arrhenius-conductance-strict-anti-on.md);
- if $0<T_1\le T_2$ and $G_0,E_a,k_B>0$, any readings agreeing with the formula throughout $[T_1,T_2]$ [increase strictly on that interval](strict-mono-on-of-eq-on.md). Agreement on the window says nothing about readings outside it;
- a fixed geometric factor [rescales the prefactor](scale-arrhenius-conductance.md), so a conductivity version
  $\sigma = \sigma_0\exp(-E_a/k_BT)$ for fixed sample geometry has the same activation energy;
- on a window $[T_1, T_2]$ with $0 < T_1 < T_2$, two channels with positive prefactors, a common $k_B > 0$ and
  distinct activation energies [do not sum to one such channel](sum-ne-single-on-window.md) with that $k_B$; data
  with distinct regions are fitted window by window.

## Context

Undergraduate level. Most reported conductive MOFs show semiconducting, thermally activated conductance; tabulated activation energies (for example 0.27 eV for Fe2(DSBDC) against 0.41 eV for Fe2(DOBDC)) come from fitting this model, and pellet values also include grain-boundary contributions.

## Sources

- L. Sun, C. H. Hendon, M. A. Minier, A. Walsh and M. Dincă, "Million-Fold Electrical Conductivity Enhancement in Fe2(DEBDC) versus Mn2(DEBDC) (E = S, O)", *Journal of the American Chemical Society* 137, 6164 (2015), [doi.org](https://doi.org/10.1021/jacs.5b02897), PMC4442594, Eq. (1), $G = G_0\exp(-E_a/kT)$, fitted to pellet
  conductance measured between 200 and 420 K, and Table 1.
- L. S. Xie, G. Skorupskii and M. Dincă, "Electrically Conductive Metal–Organic Frameworks", *Chemical Reviews* 120, 8536–8580 (2020), [doi.org](https://doi.org/10.1021/acs.chemrev.9b00766), PMC7453401, Section 1.1 ("The conductivity of semiconductors often follows an Arrhenius dependence, $\sigma = \sigma_0\exp[-(E_a/kT)]$",
  and the thermally activated grain-boundary contribution of polycrystalline pellets) and the table notes giving $E_a$ at
  300 K for materials with more than one activation region.
