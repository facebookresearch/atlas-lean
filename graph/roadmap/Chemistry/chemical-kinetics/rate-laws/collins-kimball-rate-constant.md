# Collins–Kimball rate constant for a partially absorbing sphere

Let molecules $B$ diffuse with relative diffusion coefficient $D > 0$ outside a fixed sphere of radius $R > 0$ in a radial potential $U$ differentiable within $[R, \infty)$ at every $r \ge R$ with $U(r) \to 0$ as $r \to \infty$, at thermal energy $k_B T > 0$, and suppose $r \mapsto e^{U(r)/k_B T} r^{-2}$ is integrable on $(R, \infty)$ with integral [$1/\beta$](../../../Biology/biophysics/diffusion-limited-rate/inv-beta.md) ($\beta > 0$). Given a bulk concentration $c_\infty > 0$ and a total intrinsic contact rate constant $k_r > 0$, there exists a [steady radial profile](../../../Biology/biophysics/diffusion-limited-rate/is-steady-profile.md) $c$ on $[R, \infty)$ with current $J$ satisfying $c(r) \to c_\infty$ as $r \to \infty$ and the [Collins–Kimball radiation boundary condition](collins-kimball-radiation-boundary-condition.md) $J = k_r\, c(R)$ at $r = R$; every such profile is uniquely determined on $[R, \infty)$ with $c(r) > 0$ for all $r \ge R$, and the bimolecular rate constant $k = J / c_\infty$ is

$$k = \frac{4\pi D\beta\, k_r}{k_r + 4\pi D\beta\, e^{U(R)/k_B T}}.$$

In terms of a surface reaction velocity $\kappa > 0$, $k_r = 4\pi R^2\kappa$. For $U = 0$, $\beta = R$ and this reduces to $4\pi D R\, k_r / (k_r + 4\pi D R)$. As $k_r \to \infty$, $k \to 4\pi D\beta$ (and $k \to 4\pi D R$ when $U = 0$).

## Remarks

- Equivalently, $k^{-1} = (4\pi D\beta)^{-1} + \bigl(k_r e^{-U(R)/k_B T}\bigr)^{-1}$.
- When $U = 0$, this specializes to the [Collins–Kimball rate constant without an interaction potential](collins-kimball-rate-constant-zero-potential.md); as $k_r \to \infty$, it recovers the perfectly absorbing rate constant $4\pi D\beta$ of the [steady radial current with an interaction potential](../../../Biology/biophysics/diffusion-limited-rate/current-eq.md) (and $4\pi D R$, [Smoluchowski's steady radial current](../../../Biology/biophysics/diffusion-limited-rate/current-eq-smoluchowski.md), when $U = 0$).

## Context

Graduate physical chemistry and chemical kinetics.

## Depends on

- [Is Steady Profile](../../../Biology/biophysics/diffusion-limited-rate/is-steady-profile.md)
- [Inv Beta](../../../Biology/biophysics/diffusion-limited-rate/inv-beta.md)
- [Collins–Kimball radiation boundary condition](collins-kimball-radiation-boundary-condition.md)

## Proof depends on

- [Steady radial current with nonzero contact concentration](steady-radial-current-with-contact-concentration.md)
- [Collins–Kimball rate constant without an interaction potential](collins-kimball-rate-constant-zero-potential.md)

## Sources

- M. J. Del Razo and H. Qian, *A discrete stochastic formulation for reversible bimolecular reactions via diffusion encounter*, [arXiv:1511.08798v2](https://arxiv.org/pdf/1511.08798v2), Section 1.1, pp. 4–5, and Section 3.5, p. 24 (for the $U = 0$ formula and the Collins–Kimball–Debye radiation boundary condition with potential $U(r)$); published version in *Commun. Math. Sci.* 14(6) (2016), 1741–1772, [doi:10.4310/CMS.2016.v14.n6.a13](https://doi.org/10.4310/CMS.2016.v14.n6.a13) (not read; unverified).
- M. Dibak, C. Fröhner, F. Noé, and F. Höfling, *Diffusion-influenced reaction rates in the presence of pair interactions*, [arXiv:1908.07764v1](https://arxiv.org/pdf/1908.07764v1), Section III.A, Eqs. (18)–(22), p. 4 (for the outer integrating-factor profile and Debye encounter rate); published version in *J. Chem. Phys.* 151 (2019), 164105, [doi:10.1063/1.5124728](https://doi.org/10.1063/1.5124728) (not read; unverified).
- A. Tokmakoff, *Concepts in Biophysical Chemistry*, Chemistry LibreTexts (CC BY-NC-SA 4.0, page last modified 29 August 2021), [Section 16.2 (*Diffusion to Capture with Interactions*)](https://chem.libretexts.org/Bookshelves/Biological_Chemistry/Concepts_in_Biophysical_Chemistry_%28Tokmakoff%29/04%3A_Transport/16%3A_Targeted_Diffusion/16.02%3A_Diffusion_to_Capture_with_Interactions), for the nonzero contact-concentration flux relation.
- F. Piazza, *The physics of boundary conditions in reaction–diffusion problems*, [arXiv:2204.10410v2](https://arxiv.org/pdf/2204.10410v2), Section I, Eqs. (3)–(4), p. 1, for the $U = 0$ rate constant; published version in *J. Chem. Phys.* (2022), [doi:10.1063/5.0128276](https://doi.org/10.1063/5.0128276) (not read; unverified).
- D. S. Grebenkov, *Diffusion-controlled reactions: an overview*, [arXiv:2310.01002v2](https://arxiv.org/pdf/2310.01002v2), Section III, Eq. (8) and p. 4, for the $U = 0$ rate constant and surface reactivity $\kappa = k_r / (4\pi R^2)$; published version in *Molecules* 28 (2023), 7570 (not read; unverified).
- F. C. Collins and G. E. Kimball, *Diffusion-controlled reaction rates*, *J. Colloid Sci.* 4 (1949), 425–437 (not read; unverified).
- M. R. Roussel, *Foundations of Chemical Kinetics*, IOP Publishing, 2023, [doi:10.1088/978-0-7503-5321-2](https://doi.org/10.1088/978-0-7503-5321-2), Section 11.4.1, pp. 11-14 to 11-20 (not read; unverified).
- P. Debye, *Reaction rates in ionic solutions*, *Trans. Electrochem. Soc.* 82 (1942), 265–272, [doi:10.1149/1.3071413](https://doi.org/10.1149/1.3071413), Eq. (5) (not read; unverified).
- M. von Smoluchowski, *Versuch einer mathematischen Theorie der Koagulationskinetik kolloider Lösungen*, *Z. Phys. Chem.* 92 (1917), 129–168 (not read; unverified).
- Own result: existence, uniqueness on $[R, \infty)$, and strict positivity of the steady profile, the $k_r \to \infty$ limit, and the first-hand derivation of the combined rate constant with an interaction potential from the open-access sources above (Roussel 2023, Section 11.4.1 is carried over unverified above) are derived here.
