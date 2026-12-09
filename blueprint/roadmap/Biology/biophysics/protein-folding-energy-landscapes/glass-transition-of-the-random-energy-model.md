# Glass transition of the random energy model

For the random energy model of $M = \gamma^N$ Gaussian non-native states, the thermodynamic free energy undergoes a phase transition at the glass temperature $T_g = \Delta E / (k_B \sqrt{2 N \ln\gamma})$, below which the configurational entropy vanishes and the free energy freezes at $E_g = E_0 - \Delta E\sqrt{2 N \ln\gamma}$.

**Setting.** Take the random energy model with parameters $N \ge 1$, $\gamma > 1$, $E_0 \in \mathbb{R}$, $\Delta E > 0$, $k_B > 0$, and microcanonical entropy $S_{\mathrm{REM}}(E)$ on $|E - E_0| \le \Delta E\sqrt{2 N \ln\gamma}$. Define the **glass transition temperature** and **ground-state energy** by

$$T_g = \frac{\Delta E}{k_B \sqrt{2 N \ln\gamma}} > 0, \qquad E_g = E_0 - \Delta E \sqrt{2 N \ln\gamma}.$$

**Theorem (REM thermodynamic glass transition).** Minimizing the Legendre–Fenchel functional $E - T S_{\mathrm{REM}}(E)$ over the entropy support $|E - E_0| \le \Delta E\sqrt{2 N \ln\gamma}$ at temperature $T > 0$ gives the equilibrium free energy

$$F_{\mathrm{REM}}(T) = \begin{cases} E_0 - N k_B T \ln\gamma - \dfrac{\Delta E^2}{2 k_B T}, & T > T_g, \\[6pt] E_g, & 0 < T \le T_g. \end{cases}$$

For $T > T_g$, the minimizer $E^*(T) = E_0 - \Delta E^2 / (k_B T)$ lies strictly inside the support with positive entropy

$$S_{\mathrm{REM}}(E^*(T)) = k_B N \ln\gamma\, \bigl(1 - (T_g / T)^2\bigr) > 0;$$

for $0 < T \le T_g$, the minimizer sticks at the lower boundary $E^*(T) = E_g$ with zero entropy. Both $F_{\mathrm{REM}}$ and $F_{\mathrm{REM}}'$ are continuous at $T = T_g$, while the heat capacity has a jump discontinuity there.

## Depends on

- [Random energy model of heteropolymer folding](random-energy-model-of-protein-folding.md)

## Proof depends on

- [Random energy model of heteropolymer folding](random-energy-model-of-protein-folding.md)

## Sources

- B. Derrida, "Random-energy model: An exactly solvable model of disordered systems", *Physical Review B* 24(5) (1981), 2613–2626, Sec. II (free energy and freezing transition). <https://doi.org/10.1103/PhysRevB.24.2613>
- J. D. Bryngelson and P. G. Wolynes, "Spin glasses and the statistical mechanics of protein folding", *Proceedings of the National Academy of Sciences* 84(21) (1987), 7524–7528. <https://doi.org/10.1073/pnas.84.21.7524>
- J. N. Onuchic, Z. Luthey-Schulten, and P. G. Wolynes, "Theory of Protein Folding: The Energy Landscape Perspective", *Annual Review of Physical Chemistry* 48 (1997), 545–600, Sec. "Thermodynamics of Folding". <https://doi.org/10.1146/annurev.physchem.48.1.545>
