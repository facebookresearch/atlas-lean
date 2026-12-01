# Optimization of concentrating effectiveness in a central-core model of the inner medulla

This page defines a parameter-optimization problem posed on a steady central-core model of the renal inner medulla, the
interval $0 \le x \le L$, together with that model.

**The model.** Descending thin limbs ($i = 1$) and ascending thin limbs ($i = 2$) of loops turning at every depth
$y \in [x, L]$, a composite collecting duct ($i = 3$) and a central core ($i = 4$) carry water flow $F_{iv}$ and
concentrations $C_{i,k}$. The solutes are sodium ($k = 1$), urea ($k = 2$) and, in the collecting duct only, a nonreabsorbable
solute ($k = 3$). The fraction of loops reaching depth $x$ is
$w_l(x) = \bigl(1 - 0.95\, a^{1/16}(x/L)^2\bigr) e^{-2.8 a^2 x/L}$, with a scaling factor $a > 0$. In the source's
optimization, $a$ varies in $[0.85, 1.15]$ (base value 1). The page adds the model restriction
$0.95\, a^{1/16} \le 1$. Under it $w_l \ge 0$ and $w_l' \le 0$ on $[0, L]$, so $-w_l'$ is a nonnegative loop density
(derived). For a limb $i \in \{1, 2\}$ reaching depth $y$,

$$\partial_x F_{iv} = J_{iv}, \qquad
\partial_t C_{i,k} = \frac{1}{A_i}\bigl(-F_{iv}\,\partial_x C_{i,k} - C_{i,k} J_{iv} + J_{i,k}\bigr),$$

$$J_{iv} = 2\pi r_i P_{f,i} \bar V_w \sum_{k=1,2} \phi_k\,(C_{i,k} - C_{4,k}), \qquad
J_{i,k} = -2\pi r_i\left(P_{i,k}(C_{i,k} - C_{4,k}) + \frac{V_{\max,i,k}\, C_{i,k}}{K_{M,i,k} + C_{i,k}}\right).$$

Here $L > 0$, the cross-sectional areas $A_i$ and radii $r_i$ are positive, $K_{M,i,k} > 0$ and $C_{i,k} \ge 0$ (page
restrictions). The collecting duct and central core obey the analogous equations without $y$; the collecting-duct radius is scaled by
$w_{CD}(x) = \bigl(1 - 0.9616\, b^{1/16}(x/L)^2\bigr) e^{-2.5 b^2 x/L}$, with $b > 0$, varied in
the source's optimization in $[0.85, 1.15]$ (base value 1). The page adds the analogous restriction
$0.9616\, b^{1/16} \le 1$, which keeps $w_{CD}$ nonnegative. The central core receives the total fluxes

$$J_{4,k}(x) = -\Bigl(\bar J_{1,k}(x) + \bar J_{2,k}(x) + n_{CD} J_{3,k}(x)\Bigr), \qquad
\bar J_{i,k}(x) = \int_x^L J_{i,k}(x, y)\,\bigl(-w_l'(y)\bigr)\, dy,$$

for $k = v, 1, 2$, with $n_{CD}$ collecting ducts per loop. The boundary conditions are as follows:

- the inflow concentrations and flows of the descending limbs and the duct are prescribed at $x = 0$, including
  $F_{1v}(0, y) = \gamma\bigl(F_{1vS} + (F_{1vL} - F_{1vS})\, y/L\bigr)$;
- the limbs are continuous at each bend, $C_{2,k}(y, y) = C_{1,k}(y, y)$ and $F_{2v}(y, y) = -F_{1v}(y, y)$;
- the core is closed at the tip, $F_{4v}(L) = 0$, which at steady state gives $C_{4,k}(L) = J_{4,k}(L)/J_{4v}(L)$ when $J_{4v}(L) \ne 0$.

**The optimization problem.** For each admissible parameter vector $z$ with bounds $z_\ell\le z\le z_u$, take a specified steady solution of the model as an input to the objective; existence and uniqueness of that solution are not asserted here. Require positive plasma osmolality $P>0$ (a page restriction). On these supplied solutions, maximize

$$E(z) = \frac{U}{P}(z) - \rho\,\bigl(F_{3v}(L; z) - F^E_{3v}\bigr)^2 .$$

Here $U/P$ is the ratio of the steady urine osmolality to the plasma osmolality. This page reads the urine osmolality as
$\sum_{k=1}^{3} \phi_k C_{3,k}(L)$. The source states the osmolality formula only for the descending-limb inflow, as
$\sum_{k=1,2} \phi_k C_{1,k}$, and lists the osmotic coefficient of the nonreabsorbable solute in Table 1 together with
that of NaCl. In the formula,
$F_{3v}(L; z)$ is the steady urine flow, $F^E_{3v}$ is an experimental urine flow, and $\rho > 0$ is a penalty parameter.

## Depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md), for the active transport term

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the original JATS of the NIH author manuscript. It uses
display equations (1)–(15), read as MathML trees, the text of Sections 2.1, 2.2 and 3.2, and the osmotic coefficients and parameter
ranges of Tables 1 and 2A. The restrictions on $a$ and $b$ are model restrictions added here. The source's ranges $[0.85, 1.15]$ lie
inside them.

The central-core model follows the authors' earlier inner-medulla model; the
optimization problem is the source's own contribution. A second objective in the source replaces $U/P$ by the free
water absorption rate and penalizes the urine sodium and urea flows instead. The optima, found with reduced-gradient
and quasi-Newton methods, are numerical.

## Sources

- M. Marcano, A. T. Layton and H. E. Layton, "Maximum urine concentrating capability in a mathematical model of the
  inner medulla of the rat kidney", *Bulletin of Mathematical Biology* 72(2), 314–339 (2010),
  <https://doi.org/10.1007/s11538-009-9448-0>; PubMed Central NIH author manuscript PMC2877498 (NIHMS159763), original
  JATS XML retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (183,989 bytes, sha256
  1c1e9cb91ab2415e29a95e1c44214d50875ac508c147818bbbd0ba5d2ba5843e): Sections 2.1, 2.2 and 3.2, Eqs. (1)–(15), and
  Table 2A.
