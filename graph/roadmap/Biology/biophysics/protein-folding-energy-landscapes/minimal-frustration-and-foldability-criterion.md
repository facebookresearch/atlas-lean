# Minimal frustration and the foldability criterion

Adding a single native conformation of energy $E_N < E_0$ to the random energy model yields a folding transition above the glass temperature ($T_f > T_g$) if and only if the dimensionless stability gap $\xi = (E_0 - E_N) / (\Delta E \sqrt{2 N \ln\gamma})$ strictly exceeds $1$, in which case $T_f / T_g = \xi + \sqrt{\xi^2 - 1}$.

**Setting.** Augment the random energy model ($N \ge 1$, $\gamma > 1$, $E_0 \in \mathbb{R}$, $\Delta E > 0$, $k_B > 0$) with a single non-degenerate native state of energy $E_N < E_0$ and zero entropy. Set the **stability gap** $\delta E_s = E_0 - E_N > 0$ and the normalized gap ratio

$$\xi = \frac{\delta E_s}{\Delta E \sqrt{2 N \ln\gamma}} > 0.$$

The thermodynamic **folding temperature** $T_f > T_g$ is defined as a solution of $F_{\mathrm{REM}}(T_f) = E_N$ on the unfrustrated (liquid-like) branch $T > T_g$.

**Theorem (Minimal-frustration foldability criterion).**

1. A folding transition temperature $T_f > T_g$ solving $F_{\mathrm{REM}}(T_f) = E_N$ exists if and only if $\xi > 1$, equivalently $E_N < E_g = E_0 - \Delta E\sqrt{2 N \ln\gamma}$.
2. Whenever $\xi > 1$, the solution $T_f > T_g$ is unique and satisfies

$$\frac{T_f}{T_g} = \xi + \sqrt{\xi^2 - 1} > 1.$$

3. For $T_g < T < T_f$ one has $E_N < F_{\mathrm{REM}}(T)$, so the native state is thermodynamically favored above $T_g$; conversely, if $\xi \le 1$, then $E_N \ge E_g \ge F_{\mathrm{REM}}(T)$ for every $T > 0$ (strictly for $T > T_g$), and no thermodynamic folding transition occurs above $T_g$.

## Depends on

- [Random energy model of heteropolymer folding](random-energy-model-of-protein-folding.md)
- [Glass transition of the random energy model](glass-transition-of-the-random-energy-model.md)

## Proof depends on

- [Glass transition of the random energy model](glass-transition-of-the-random-energy-model.md)

## Sources

- R. A. Goldstein, Z. A. Luthey-Schulten, and P. G. Wolynes, "Optimal protein-folding codes from spin-glass theory", *Proceedings of the National Academy of Sciences* 89(11) (1992), 4918–4922, Eqs. (1)–(6). <https://doi.org/10.1073/pnas.89.11.4918>
- J. N. Onuchic, Z. Luthey-Schulten, and P. G. Wolynes, "Theory of Protein Folding: The Energy Landscape Perspective", *Annual Review of Physical Chemistry* 48 (1997), 545–600, Sec. "The Ratio Tf/Tg". <https://doi.org/10.1146/annurev.physchem.48.1.545>
