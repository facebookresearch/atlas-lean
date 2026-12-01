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
- the steady chloride profile $C_{SS}$ is positive, twice continuously differentiable and strictly monotone, with $C_{SS}'$
  nonvanishing on $[0, 1]$, and the interstitial profile $C_e$ is continuously differentiable; $K$ is then differentiable
  at $C_{SS}$, since $K_M > 0$;
- $e^{k_+ L_0} \ne e^{k_- L_0}$, so that the coefficients $c_\pm$ below are defined. This is equivalent to
  $2L_0\sqrt{(16\mu\alpha)^2 + 16\mu\alpha\lambda} \notin 2\pi i\,\mathbb{Z}$, for either branch of the root. Besides $L_0 \ne 0$, it
  excludes $(16\mu\alpha)^2 + 16\mu\alpha\lambda = 0$ and the resonant real values
  $\lambda = -16\mu\alpha - (n\pi/L_0)^2/(16\mu\alpha)$, $n \ge 1$. At these resonant values with $n\ge1$, the problem for $g$ below has no
  solution with $g(0) = 1$ (derived); no such nonexistence claim is made for the separately excluded double-root case;
- the perturbations are infinitesimal: $C = C_{SS} + \varepsilon C_\varepsilon$, $P = P_{SS} + \varepsilon P_\varepsilon$ and
  $R = 1 + \varepsilon R_\varepsilon$ with $R_\varepsilon = \alpha P_\varepsilon$, and only terms of order $\varepsilon$ are kept;
- the perturbations are separable modes, $C_\varepsilon(x, t) = f(x) e^{\lambda t}$ with $f(0) = 0$, and
  $P_\varepsilon(x, t) = P'(C_{op}) f(1)\, g(x)\, e^{\lambda (t - \tau)}$.

Here $P'(C_{op})$ is the derivative of the feedback response at the target concentration. Differentiating
$K_1 \tanh(K_2(C_{op} - C))$ gives $P'(C_{op}) = -K_1 K_2$. The profile $g$ solves $g'' - 16\mu\alpha\, (2g' + \lambda g) = 0$
with $g(0) = 1$ and $g(L_0) = 0$:

$$g(x) = c_+ e^{k_+ x} + c_- e^{k_- x}, \qquad k_\pm = 16\mu\alpha \pm \sqrt{(16\mu\alpha)^2 + 16\mu\alpha\lambda}, \qquad
c_\pm = \pm\frac{e^{k_\mp L_0}}{e^{k_- L_0} - e^{k_+ L_0}} .$$

Then a nontrivial mode with $f(1) \ne 0$ requires $\lambda$ to satisfy

$$1 = \gamma\, e^{-\lambda\tau} \int_0^1 e^{-\lambda(1 - x)} \left(\frac{g'(x)}{8\mu} - 2\alpha\, g(x)
\Bigl(\lambda \frac{C_{SS}(x)}{C_{SS}'(x)} + 2\Bigr)\right) \exp\Bigl(-\int_x^1 \frac{\kappa\, C_e'(y)}{C_{SS}'(y)}\, dy\Bigr)\, dx,$$

with feedback gain

$$\gamma = P'(C_{op})\, C_{SS}'(1) = -K_1 K_2\, C_{SS}'(1).$$

This is a formal linear-stability condition for the model under the assumptions above. It is not a statement about
solutions of the nonlinear model.

## Depends on

- [Tubuloglomerular feedback model with a compliant thick ascending limb](tgf-model-with-a-compliant-thick-ascending-limb.md)

## Proof depends on

- [Tubuloglomerular feedback model with a compliant thick ascending limb](tgf-model-with-a-compliant-thick-ascending-limb.md)

## Context

The derivation linearizes the pressure equation about the linear steady profile, giving
$\partial_t P_\varepsilon + 2\,\partial_x P_\varepsilon = \frac{1}{16\mu\alpha}\, \partial_x^2 P_\varepsilon$ with
$P_\varepsilon(0, t) = P'(C_{op})\, C_\varepsilon(1, t - \tau)$ and $P_\varepsilon(L_0, t) = 0$. It then linearizes the
chloride equation, solves the resulting first-order equation for $f$, sets $x = 1$, and uses
$K'(C_{SS}) + \kappa = (\kappa C_e' - C_{SS}'')/C_{SS}'$. That identity comes from differentiating the steady equation
$C_{SS}' = -K(C_{SS}) - \kappa(C_{SS} - C_e)$.

This page was checked clause by clause on 2026-12-01 against the original JATS. It uses display equations (11)–(41),
read as MathML trees, and the Section 3 text: the nondimensionalization, the linear steady pressure, the normalized
radius and flow, the separable modes and $f(0) = 0$. The monotonicity of $C_{SS}$ and the nonvanishing conditions are
this page's own hypotheses, needed for the divisions.

Several intermediate equations in the source have printing errors that do not affect the final equation:

- in Eq. (27) "$(1 = \varepsilon R_\varepsilon)^2$" stands for $(1 + \varepsilon R_\varepsilon)^2$;
- Eq. (36) prints $\kappa C_e''$ where the derivative identity gives $\kappa C_e'$, as Eq. (37) uses;
- the sentence before Eq. (37) gives $P'(C_{op}) = K_1 K_2$, while Eq. (38) and the feedback law give $-K_1 K_2$;
- Eq. (26) prints the exponent as $k \mp L_0$; the boundary conditions $g(0) = 1$ and $g(L_0) = 0$ hold exactly for the
  reading $k_\mp L_0$ used here (derived).

The gain and the integrand here follow Eqs. (5), (31) and (37)–(38) read together.

In the source, the rigid-tube limit $\alpha \to 0$ makes $g$ linear and recovers the rigid-TAL characteristic equation with
$\gamma = 8\mu L_0\, \gamma_{\mathrm{rigid}}$ (Eqs. (39)–(41)).

## Sources

- A. T. Layton, "Feedback-mediated dynamics in a model of a compliant thick ascending limb", *Mathematical Biosciences*
  228(2), 185–194 (2010), <https://doi.org/10.1016/j.mbs.2010.10.002>; PubMed Central NIH author manuscript PMC2991496
  (NIHMS245094), original JATS XML retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (168,428 bytes, sha256
  52f2bde0bcf69a4041071991bafc7a871da8fe3b2314683fdd30b46700d30be1): Section 3, Eqs. (11)–(41).
