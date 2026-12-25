# Steady radial current with nonzero contact concentration

Let $D, k_B T, R > 0$, let $U$ be a radial interaction potential having derivative $U'(r)$ within $[R, \infty)$ at every $r \ge R$ with $U(r) \to 0$ as $r \to \infty$, and suppose $r \mapsto e^{U(r)/k_B T} r^{-2}$ is integrable on $(R, \infty)$ with integral [$1/\beta$](../../../Biology/biophysics/diffusion-limited-rate/inv-beta.md) (so $\beta > 0$). Let $c$ be any [steady radial profile](../../../Biology/biophysics/diffusion-limited-rate/is-steady-profile.md) on $[R, \infty)$ with constant current $J$ and asymptotic concentration $c(r) \to c_\infty$ as $r \to \infty$.

Writing $\phi(r) = e^{U(r)/k_B T} c(r)$, the flux equation becomes $\phi'(r) = \frac{J}{4\pi D} e^{U(r)/k_B T} r^{-2}$ for all $r \ge R$, and integrating from $r$ to $\infty$ yields

$$c(r) = e^{-U(r)/k_B T}\left(c_\infty - \frac{J}{4\pi D} \int_r^\infty e^{U(s)/k_B T} s^{-2}\, ds\right) \qquad (r \ge R).$$

Evaluating at $r = R$ gives the contact-concentration relation

$$c(R) = e^{-U(R)/k_B T}\left(c_\infty - \frac{J}{4\pi D\beta}\right), \qquad\text{equivalently}\qquad J = 4\pi D\beta\bigl(c_\infty - e^{U(R)/k_B T} c(R)\bigr).$$

## Remarks

- Setting $c(R) = 0$ recovers $J = 4\pi D\beta c_\infty$, the flux formula of the [steady radial current with an interaction potential](../../../Biology/biophysics/diffusion-limited-rate/current-eq.md).

## Context

Graduate physical chemistry and reaction–diffusion kinetics.

## Depends on

- [Is Steady Profile](../../../Biology/biophysics/diffusion-limited-rate/is-steady-profile.md)
- [Inv Beta](../../../Biology/biophysics/diffusion-limited-rate/inv-beta.md)

## Proof depends on

None.

## Sources

- M. Dibak, C. Fröhner, F. Noé, and F. Höfling, *Diffusion-influenced reaction rates in the presence of pair interactions*, [arXiv:1908.07764v1](https://arxiv.org/pdf/1908.07764v1), Section III, Eqs. (10)–(11), p. 3, and Section III.A, Eqs. (18)–(20), p. 4 (identifying $p_> = c$, $c_A = c_\infty$, $K = J$, $\beta_{\mathrm{Dibak}} = (k_B T)^{-1}$, and $g(r) = e^{\beta_{\mathrm{Dibak}} U(r)} r^{-2}$); published version in *J. Chem. Phys.* 151 (2019), 164105, [doi:10.1063/1.5124728](https://doi.org/10.1063/1.5124728) (not read; unverified).
- A. Tokmakoff, *Concepts in Biophysical Chemistry*, Chemistry LibreTexts (CC BY-NC-SA 4.0, page last modified 29 August 2021), [Section 16.2 (*Diffusion to Capture with Interactions*)](https://chem.libretexts.org/Bookshelves/Biological_Chemistry/Concepts_in_Biophysical_Chemistry_%28Tokmakoff%29/04%3A_Transport/16%3A_Targeted_Diffusion/16.02%3A_Diffusion_to_Capture_with_Interactions), final displayed flux formula for nonzero contact concentration $C_A(R_0)$ with $U_{AB}(\infty) = 0$.
