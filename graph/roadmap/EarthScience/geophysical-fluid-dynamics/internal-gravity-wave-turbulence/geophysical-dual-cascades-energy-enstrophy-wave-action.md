# Dual energy, enstrophy, helicity, and wave-action cascades in geophysical turbulence

When two inviscid turbulent invariants obey a power-law spectral inequality $|E_A(k)| \le c k^{-n} E_B(k)$ or $|E_B(k)| \le c k^n E_A(k)$ with the dominating spectrum strictly positive, steady viscous and drag flux bounds forbid a constant forward cascade of $A$ or a constant inverse cascade of $B$.

**Cascade-direction bounds for multiple invariants (Alexakis and Biferale 2018, §3.5, Eqs. (80)–(83)).** Consider a forced-dissipative turbulent flow forced around wavenumber $k_{\mathrm{in}} > 0$ with two inviscid quadratic invariants $A$ and $B$ having shell spectra $E_A(k)$ and $E_B(k)$, viscous dissipation spectra $\nu k^2 E_A(k)$ and $\nu k^2 E_B(k)$ (total viscous dissipation rate $\varepsilon_{\nu, B} = \nu \sum_{k'} (k')^2 E_B(k')$ for $B$), and large-scale drag spectra $\alpha E_A(k)$ and $\alpha E_B(k)$ (total drag dissipation rate $\varepsilon_{\alpha, A} = \alpha \sum_{k'} E_A(k')$ for $A$).

1. **Obstruction to a forward cascade of $A$ (Eqs. (80)–(81)):** Assume $E_B(k) > 0$ and there exist constants $c > 0$ and $n > 0$ such that $|E_A(k)| \le c k^{-n} E_B(k)$ for all wavenumbers $k$. In a forward-cascade regime where viscous dissipation is dominated by large wavenumbers, for any $k$ in the inertial range $k_{\mathrm{in}} < k \ll k_\nu$ the flux $\Pi_A(k)$ of $A$ obeys

    $$
    |\Pi_A(k)| \le \nu \sum_{k' = k}^\infty (k')^2 |E_A(k')| \le c \nu k^{-n} \sum_{k' = k}^\infty (k')^2 E_B(k') \le c \varepsilon_{\nu, B} k^{-n},
    $$

    so unless $\varepsilon_{\nu, B}$ diverges, $\Pi_A(k)$ cannot remain nonzero and constant and decays at least as $k^{-n}$, ruling out a forward cascade of $A$.

2. **Obstruction to an inverse cascade of $B$ (Eqs. (82)–(83)):** Assume $E_A(k) > 0$ and there exist constants $c > 0$ and $n > 0$ such that $|E_B(k)| \le c k^n E_A(k)$ for all wavenumbers $k$. In an inverse-cascade regime where drag dissipation is dominated by small wavenumbers, for any $k$ in the inertial range $k_\alpha \ll k < k_{\mathrm{in}}$ the flux $\Pi_B(k)$ of $B$ obeys

    $$
    |\Pi_B(k)| \le \alpha \sum_{k' = 0}^k |E_B(k')| \le c \alpha k^n \sum_{k' = 0}^k E_A(k') \le c \varepsilon_{\alpha, A} k^n,
    $$

    so $\Pi_B(k)$ decays at least as $k^n$ as $k \to 0$, ruling out an inverse cascade of $B$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Alexakis and L. Biferale, *Cascades and transitions in turbulent flows*, Phys. Rep. 767–769 (2018), 1–101, Section 3.5, Eqs. (80)–(83), [DOI:10.1016/j.physrep.2018.08.001](https://doi.org/10.1016/j.physrep.2018.08.001) (author copy: [arXiv:1808.06186](https://arxiv.org/abs/1808.06186)).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Chapters 11–12, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
