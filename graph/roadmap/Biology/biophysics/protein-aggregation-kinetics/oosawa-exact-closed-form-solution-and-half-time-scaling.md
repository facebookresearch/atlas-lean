# Exact hyperbolic-secant solution and early-time scaling of Oosawa–Asakura kinetics

For unseeded initial conditions ($P(0) = 0, M(0) = 0, m(0) = m_{\mathrm{tot}} > 0$), the Oosawa–Asakura nucleated polymerization ODEs integrate in closed form to $M(t) = m_{\mathrm{tot}}\bigl(1 - \operatorname{sech}^{2/n_c}(\sqrt{n_c/2}\,\lambda t)\bigr)$ with $\lambda = \sqrt{2 k_n k_+ m_{\mathrm{tot}}^{n_c}}$, exhibiting quadratic early-time growth and lag-time scaling exponent $-n_c/2$.

**Theorem (Oosawa; Cohen–Vendruscolo–Welland–Dobson–Terentjev–Knowles).** Let $n_c \ge 2$, $k_n > 0$, $k_+ > 0$, and $m_{\mathrm{tot}} > 0$, and consider the unseeded initial-value problem for the Oosawa–Asakura ODEs $\dot P = k_n m^{n_c}$, $\dot m = -2 k_+ m P$ with $P(0) = 0$ and $m(0) = m_{\mathrm{tot}}$. Define the characteristic rate constant

$$
\lambda = \sqrt{2 k_n k_+ m_{\mathrm{tot}}^{n_c}} > 0, \qquad \omega = \sqrt{\frac{n_c}{2}}\, \lambda = \sqrt{n_c k_+ k_n m_{\mathrm{tot}}^{n_c}} > 0.
$$

**1. (Closed-form polymer mass and monomer trajectory.)** For all $t \ge 0$, the exact unseeded solution is (Cohen et al. 2011, Section I Eq. (1), Table I, and Appendix Eqs. (91)–(92))

$$
m(t) = m_{\mathrm{tot}}\, \operatorname{sech}^{2/n_c}\!\left(\sqrt{\frac{n_c}{2}}\, \lambda t\right), \qquad M(t) = m_{\mathrm{tot}}\left[1 - \operatorname{sech}^{2/n_c}\!\left(\sqrt{\frac{n_c}{2}}\, \lambda t\right)\right].
$$

(More generally, for seeded initial data $P(0) \ge 0, m(0) \in (0, m_{\mathrm{tot}}]$, $M(t) = m_{\mathrm{tot}} - m(0)[\mu \operatorname{sech}(\nu + \lambda_0 \beta^{-1/2}\mu t)]^\beta$ with $\beta = 2/n_c$, $\lambda_0 = \sqrt{2 k_n k_+ m(0)^{n_c}}$, $\gamma = P(0) k_+ n_c / (\beta^{-1/2}\lambda_0)$, $\mu = \sqrt{1 + \gamma^2}$, and $\nu = \operatorname{arsinh}(\gamma)$, Cohen et al. 2011, Table I and Eq. (92).)

**2. (Early-time quadratic growth and lag-time exponent.)** In the unseeded regime, early-time polymerized mass grows quadratically as $M(t) \approx \frac{1}{2} m_{\mathrm{tot}} \lambda^2 t^2 = k_+ k_n m_{\mathrm{tot}}^{n_c + 1} t^2$, and the characteristic lag-time scaling exponent with respect to initial monomer concentration $m_{\mathrm{tot}}$ is $-n_c / 2$ (Cohen et al. 2011, Table I).

## Depends on

- [Oosawa–Asakura nucleated polymerization moment ODEs](oosawa-asakura-nucleated-polymerization-odes.md)

## Proof depends on

- [Oosawa–Asakura nucleated polymerization moment ODEs](oosawa-asakura-nucleated-polymerization-odes.md)

## Sources

- S. I. A. Cohen, M. Vendruscolo, M. E. Welland, C. M. Dobson, E. M. Terentjev, and T. P. J. Knowles, "Nucleated polymerization with secondary pathways. I. Time evolution of the principal moments", *The Journal of Chemical Physics* 135 (2011), 065105, Section I Eq. (1), Table I, and Appendix Eqs. (85)–(92), [doi:10.1063/1.3608916](https://doi.org/10.1063/1.3608916).
- F. Oosawa and M. Kasai, "A theory of linear and helical aggregations of macromolecules", *Journal of Molecular Biology* 4 (1962), 10–21, Section 4, Eqs. (32)–(35), [doi:10.1016/S0022-2836(62)80112-0](https://doi.org/10.1016/S0022-2836(62)80112-0).
