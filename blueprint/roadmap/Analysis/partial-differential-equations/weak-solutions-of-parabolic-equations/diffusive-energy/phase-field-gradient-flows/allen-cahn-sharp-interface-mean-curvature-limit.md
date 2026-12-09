# Sharp-interface motion-by-mean-curvature limit of the Allen–Cahn equation

Under diffusive time rescaling ($\varepsilon^{-2}$ reaction rate), the zero level sets of Allen–Cahn solutions converge as $\varepsilon \to 0^+$ to hypersurfaces evolving by motion by mean curvature $V = -\kappa$ in the viscosity level-set sense and, varifold-theoretically, to integral Brakke flow.

Let $d \ge 2$, let $F(u) = \frac{1}{4}(u^2 - 1)^2$ with $F'(u) = u^3 - u$, and consider the rescaled Allen–Cahn equation on $\mathbb{R}^d \times (0, T]$:

$$
u^\varepsilon_t = \Delta u^\varepsilon - \frac{1}{\varepsilon^2} F'(u^\varepsilon).
$$

**(1) Level-set viscosity limit (Evans–Soner–Souganidis).** Let $\Gamma_0 = \partial\Omega_0$ be a compact smooth hypersurface bounding an open set $\Omega_0 \subset \mathbb{R}^d$, let $w_0 \in C(\mathbb{R}^d)$ be continuous and constant outside a compact set with $w_0 > 0$ on $\Omega_0$, $w_0 < 0$ on $\mathbb{R}^d \setminus \overline{\Omega}_0$, and $\Gamma_0 = \{w_0 = 0\}$, and let $w(x, t)$ be the unique viscosity solution of the mean-curvature level-set PDE

$$
w_t = |\nabla w|\,\operatorname{div}\!\left(\frac{\nabla w}{|\nabla w|}\right), \qquad w(\cdot, 0) = w_0.
$$

For well-prepared initial data $u^\varepsilon(x, 0) = \tanh(d_{\Gamma_0}(x) / (\varepsilon \sqrt{2}))$ (where $d_{\Gamma_0}$ is the signed distance positive on $\Omega_0$), as $\varepsilon \to 0^+$, $u^\varepsilon(x, t) \to +1$ locally uniformly on $\{w > 0\}$ and $u^\varepsilon(x, t) \to -1$ locally uniformly on $\{w < 0\}$.

**(2) Varifold Brakke-flow limit and integrality (Ilmanen; Tonegawa).** Along any sequence $\varepsilon_k \to 0^+$ with well-prepared initial data having uniformly bounded diffuse energy, nonpositive initial discrepancy $\xi_{\varepsilon_k}(\cdot, 0) \le 0$ (the gradient minus potential energy density), and initial energy measures converging weakly to $c_0 \mathcal{H}^{d-1}\llcorner \Gamma_0$, a subsequence of the diffuse energy measures

$$
d\mu^\varepsilon_t = \left(\frac{\varepsilon}{2}|\nabla u^\varepsilon(x, t)|^2 + \frac{1}{\varepsilon} F(u^\varepsilon(x, t))\right) dx
$$

converges as Radon measures to $c_0 \,\mu_t$, where $\{\mu_t\}_{t \ge 0}$ is a Brakke motion by mean curvature of $(d - 1)$-varifolds (Ilmanen 1993) whose limit varifolds are integer-rectifiable for a.e. $t > 0$ (Tonegawa 2003).

## Depends on

- [Energy dissipation, mass conservation, and well-posedness of Allen–Cahn and Cahn–Hilliard equations](allen-cahn-and-cahn-hilliard-energy-dissipation.md)
- [Continuous maximum bound principle for the Allen–Cahn equation](allen-cahn-continuous-maximum-bound-principle.md)
- [Modica–Mortola sharp-interface Gamma-convergence](modica-mortola-sharp-interface-gamma-convergence.md)

## Proof depends on

- [Continuous maximum bound principle for the Allen–Cahn equation](allen-cahn-continuous-maximum-bound-principle.md)
- [Modica–Mortola sharp-interface Gamma-convergence](modica-mortola-sharp-interface-gamma-convergence.md)

## Expansion

A complete breakdown of this frontier node should separate the following sub-results:

1. Viscosity-solution framework for the mean-curvature level-set PDE and comparison principle (Evans–Spruck; Chen–Giga–Goto).
2. Sub- and supersolution barriers built from the shifted standing-wave profile $q((d(x, t) \pm C\varepsilon^2 t)/\varepsilon)$ proving local uniform convergence on $\{w > 0\}$ and $\{w < 0\}$ (Evans–Soner–Souganidis 1992).
3. Monotonicity formula and nonpositive discrepancy estimate $\xi_\varepsilon \le 0$ for the rescaled Allen–Cahn flow (Ilmanen 1993).
4. Passing to the limit in the first variation of energy measures to obtain Brakke's inequality (Ilmanen 1993) and proving integer rectifiability of the limit varifolds (Tonegawa 2003).

## Sources

- [L. C. Evans, H. M. Soner and P. E. Souganidis, *Phase transitions and generalized motion by mean curvature*, Comm. Pure Appl. Math. 45(9) (1992), 1097–1123](https://doi.org/10.1002/cpa.3160450903), Theorem 1.1.
- [T. Ilmanen, *Convergence of the Allen–Cahn equation to Brakke's motion by mean curvature*, J. Differential Geom. 38(2) (1993), 417–461](https://doi.org/10.4310/jdg/1214454300), Section 1.3 and Section 13.
- [Y. Tonegawa, *Integrality of varifolds in the singular limit of reaction-diffusion equations*, Hiroshima Math. J. 33(3) (2003), 323–341](https://doi.org/10.32917/hmj/1150997978), Theorem 2.1.
