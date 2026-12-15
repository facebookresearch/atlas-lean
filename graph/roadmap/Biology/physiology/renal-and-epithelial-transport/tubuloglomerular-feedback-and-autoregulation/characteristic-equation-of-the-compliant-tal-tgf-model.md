# Characteristic equation of the compliant thick-ascending-limb TGF model

Write the [compliant thick-ascending-limb TGF model](tgf-model-with-a-compliant-thick-ascending-limb.md) in the source's
nondimensional variables. Position is scaled by the TAL length $L$, so the macula densa sits at $x = 1$; the source keeps
the symbol $L_0$ for the scaled collecting-duct end. Time is scaled by the TAL transit time $T_o = \pi R_o^2 L / Q_o$. With
$\partial R/\partial P$ replaced by $\alpha$, the pressure equation becomes

$$\partial_t P - \frac{R^2}{4\mu\alpha}\, \partial_x R\, \partial_x P = \frac{R^3}{16\mu\alpha}\, \partial_x^2 P,$$

and the chloride equation becomes

$$R^2\, \partial_t C = -2RC\, \partial_t R - Q\, \partial_x C - \Bigl(K(C) + \kappa\,(C - C_e)\Bigr), \qquad K(C) = \frac{V_{\max} C}{K_M + C}.$$

Assume the following:

- at steady state the pressure is linear, $P_{SS}'(x) = -8\mu$, the radius is constant and normalized to $1$, and the flow is
  normalized to $1$;
- $\mu > 0$ and $\alpha > 0$;
- $K_M > 0$; the steady chloride profile $C_{SS}$ is positive, twice continuously differentiable and strictly monotone,
  with $C_{SS}'$ nonvanishing on $[0, 1]$, and the interstitial profile $C_e$ is continuously differentiable;
- $e^{k_+ L_0} \ne e^{k_- L_0}$, so that the coefficients $c_\pm$ below are defined;
- the perturbations are infinitesimal: $C = C_{SS} + \varepsilon C_\varepsilon$, $P = P_{SS} + \varepsilon P_\varepsilon$ and
  $R = 1 + \varepsilon R_\varepsilon$ with $R_\varepsilon = \alpha P_\varepsilon$, and only terms of order $\varepsilon$ are kept;
- the perturbations are separable modes, $C_\varepsilon(x, t) = f(x) e^{\lambda t}$ with $f(0) = 0$, and
  $P_\varepsilon(x, t) = P'(C_{op}) f(1)\, g(x)\, e^{\lambda (t - \tau)}$.

Here $P'(C_{op})$ is the derivative of the feedback response at the target concentration. The profile $g$ solves
$g'' - 16\mu\alpha\, (2g' + \lambda g) = 0$ with $g(0) = 1$ and $g(L_0) = 0$:

$$g(x) = c_+ e^{k_+ x} + c_- e^{k_- x}, \qquad k_\pm = 16\mu\alpha \pm \sqrt{(16\mu\alpha)^2 + 16\mu\alpha\lambda}, \qquad
c_\pm = \pm\frac{e^{k_\mp L_0}}{e^{k_- L_0} - e^{k_+ L_0}} .$$

Then a nontrivial mode with $f(1) \ne 0$ requires $\lambda$ to satisfy

$$1 = \gamma\, e^{-\lambda\tau} \int_0^1 e^{-\lambda(1 - x)} \left(\frac{g'(x)}{8\mu} - 2\alpha\, g(x)
\Bigl(\lambda \frac{C_{SS}(x)}{C_{SS}'(x)} + 2\Bigr)\right) \exp\Bigl(-\int_x^1 \frac{\kappa\, C_e'(y)}{C_{SS}'(y)}\, dy\Bigr)\, dx,$$

with feedback gain $\gamma = P'(C_{op})\, C_{SS}'(1)$, which for the feedback law of the model is

$$\gamma = -K_1 K_2\, C_{SS}'(1).$$

This is a formal linear-stability condition for the model under the assumptions above. It is not a statement about
solutions of the nonlinear model.

## Depends on

- [Tubuloglomerular feedback model with a compliant thick ascending limb](tgf-model-with-a-compliant-thick-ascending-limb.md)

## Proof depends on

- [Tubuloglomerular feedback model with a compliant thick ascending limb](tgf-model-with-a-compliant-thick-ascending-limb.md)

## Context

The statement is the source's characteristic equation (37) with the gain (38), obtained in its Section 3 from the
nondimensional equations (11)–(12), the linearization (13)–(21), the pressure mode and profile $g$ of (22)–(26) and the mode equations
(29)–(33). The source linearizes the pressure equation about the linear steady profile, solves the first-order
equation for $f$ with $f(0) = 0$, evaluates it at $x = 1$, and substitutes the identity (35)–(36) obtained by
differentiating the steady chloride equation (34). The monotonicity of $C_{SS}$, the nonvanishing conditions and the
condition on $e^{k_\pm L_0}$ are hypotheses of this page; the source divides by $C_{SS}'$ and by
$e^{k_- L_0} - e^{k_+ L_0}$ without stating them.

The page does not adopt four printed forms in the source's intermediate steps: Eq. (27) prints
"$(1 = \varepsilon R_\varepsilon)^2$" for $(1 + \varepsilon R_\varepsilon)^2$; Eq. (36) prints $\kappa C_e''$ where Eq. (37) uses
$\kappa C_e'$; the sentence before Eq. (38) gives $P'(C_{op}) = K_1 K_2$, while Eq. (38) has $-K_1 K_2$; and Eq. (26) prints
the exponent as $k \mp L_0$, written $k_\mp L_0$ here.

In the source, the rigid-tube limit $\alpha \to 0$ makes $g$ linear and recovers the rigid-TAL characteristic equation with
$\gamma = 8\mu L_0\, \gamma_{\mathrm{rigid}}$ (Eqs. (39)–(41)).

## Sources

- A. T. Layton, "Feedback-mediated dynamics in a model of a compliant thick ascending limb", *Mathematical Biosciences*
  228(2), 185–194 (2010), <https://doi.org/10.1016/j.mbs.2010.10.002>; edition used: the accepted author manuscript in
  PubMed Central, PMC2991496, whose numbering the locators follow: Section 3, Eqs. (11)–(41).
