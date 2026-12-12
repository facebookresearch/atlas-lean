# Unwinding scale and helicoid-to-spiral morphological escape in chiral crystalline ribbons

For a narrow chiral crystalline ribbon of width $W \ll L$ with stretching modulus $Y$, bending modulus $B$, and preferred twist $\Omega_0$, frustration unwinds above $W_{\mathrm{un}} = (720 B / (Y \Omega_0^2))^{1/4}$ with $\nu = 4/3$, while a helicoid-to-spiral instability at $W_c = \sqrt{2}\, W_{\mathrm{un}}$ lowers the escape size to $W_{\max} \simeq 0.85 W_{\mathrm{un}} < W_c$.

**Theorem (Hagan–Grason; original models: Ghafouri–Bruinsma, Armon–Aharoni–Moshe–Sharon).** Consider a chiral two-dimensional crystalline membrane ribbon of width $W > 0$ and unlimited length $L \gg W$, with subunit area $a_0 > 0$, in-plane stretching modulus $Y > 0$, out-of-plane bending modulus $B > 0$, and preferred chiral twist rate $\Omega_0 \neq 0$. Setting $C_{ee} = C_{pp} = 0$ in the general ribbon energy (Hagan and Grason 2021, Appendix B, Eq. (B6); Eq. (62) in the main text misprints $\Omega^4$ as $\Omega_0^4$), the per-subunit excess energy of a helicoidal ribbon of uniform twist rate $\Omega$ is

$$
\epsilon_{\mathrm{ex}}(W, \Omega) = \frac{Y a_0}{1440}\, \Omega^4 W^4 + B a_0 (\Omega - \Omega_0)^2.
$$

Define the **characteristic unwinding width** (Hagan and Grason 2021, Section III.B.3, Eq. (63))

$$
W_{\mathrm{un}} \equiv \left(\frac{720 B}{Y \Omega_0^2}\right)^{1/4} > 0.
$$

**1. (Helicoidal unwinding and escape size.)** For $W \ll W_{\mathrm{un}}$, minimizing over $\Omega$ retains approximately the preferred twist $\Omega^* \simeq \Omega_0$ with quartic frustration growth $\epsilon_{\mathrm{ex}} \sim Y \Omega_0^4 W^4$. For $W \gg W_{\mathrm{un}}$, the ribbon unwinds as $\Omega^* \simeq \Omega_0 (W_{\mathrm{un}}/W)^{4/3}$, so the residual excess energy decays with exponent $\nu = 4/3 > 1$, yielding a finite maximum self-limiting helicoidal width $W_{\max}(\text{helicoid}) \simeq 2.1 W_{\mathrm{un}}$.

**2. (Helicoid-to-spiral-ribbon instability and helicoidal self-limitation.)** Above the critical width $W_c = 4^{1/4} W_{\mathrm{un}} = \sqrt{2}\, W_{\mathrm{un}}$ (Hagan and Grason 2021, Appendix B, Eq. (B9)), helicoidal ribbons become mechanically unstable to spiral ribbons wound helically around a cylinder, which expel Gaussian curvature more rapidly and reduce the overall maximum self-limiting width to $W_{\max} \simeq 0.85 W_{\mathrm{un}}$. Because $W_{\max} < W_c$, equilibrium self-limited chiral ribbons terminate below $W_c$ and are helicoids (Hagan and Grason 2021, Section III.B.3 and Appendix B).

## Depends on

- [Open-boundary self-limiting assembly energy and shape-relaxing frustration model](dimensional-crossover-1d-fibers-to-2d-ribbons-and-sheets.md)
- [Accumulant criterion and morphological escape transition to unfrustrated bulk](morphological-escape-transition-to-unfrustrated-bulk.md)

## Proof depends on

- [Open-boundary self-limiting assembly energy and shape-relaxing frustration model](dimensional-crossover-1d-fibers-to-2d-ribbons-and-sheets.md)
- [Accumulant criterion and morphological escape transition to unfrustrated bulk](morphological-escape-transition-to-unfrustrated-bulk.md)

## Sources

- M. F. Hagan and G. M. Grason, "Equilibrium mechanisms of self-limiting assembly", *Reviews of Modern Physics* 93 (2021), 025008, Section III.B.3 Eqs. (62)–(63) and Appendix B Eqs. (B6) and (B9), [doi:10.1103/RevModPhys.93.025008](https://doi.org/10.1103/RevModPhys.93.025008).
- Original result: R. Ghafouri and R. Bruinsma, "Helicoid to spiral ribbon transition", *Physical Review Letters* 94 (2005), 138101, [doi:10.1103/PhysRevLett.94.138101](https://doi.org/10.1103/PhysRevLett.94.138101) (equations follow Hagan and Grason 2021, Appendix B).
- Original result: S. Armon, H. Aharoni, M. Moshe, and E. Sharon, "Shape selection in chiral ribbons: from seed pods to supramolecular assemblies", *Soft Matter* 10 (2014), 2733–2740, [doi:10.1039/C3SM52313F](https://doi.org/10.1039/C3SM52313F) (equations follow Hagan and Grason 2021, Appendix B).
