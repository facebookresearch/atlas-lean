# Random energy model of heteropolymer folding

The Derrida–Bryngelson–Wolynes random energy model (REM) represents the non-native conformational ensemble of a heteropolymer of length $N$ by $M = \gamma^N$ independent Gaussian energy levels of mean $E_0$ and variance $\Delta E^2$, yielding an explicit quadratic microcanonical entropy.

**Definition.** Fix chain length $N \ge 1$, conformational branching factor $\gamma > 1$ (so the total number of non-native states is $M = \gamma^N > 1$), mean non-native energy $E_0 \in \mathbb{R}$, energy standard deviation $\Delta E > 0$, and Boltzmann constant $k_B > 0$.

In the **Random Energy Model (REM)** for non-native conformations:

1. The energies $E_1, \dots, E_M$ are independent Gaussian random variables with $E_\alpha \sim \mathcal{N}(E_0, \Delta E^2)$.
2. The expected density of states is

$$\bar{\Omega}(E) = \frac{\gamma^N}{\sqrt{2\pi}\,\Delta E} \exp\!\left(-\frac{(E - E_0)^2}{2 \Delta E^2}\right).$$

3. The **leading-order microcanonical entropy** on the support $|E - E_0| \le \Delta E \sqrt{2 N \ln\gamma}$ is

$$S_{\mathrm{REM}}(E) = k_B \left(N \ln\gamma - \frac{(E - E_0)^2}{2 \Delta E^2}\right) \ge 0,$$

with lower **support edge** $E_g = E_0 - \Delta E \sqrt{2 N \ln\gamma}$ where $S_{\mathrm{REM}}(E_g) = 0$.

*Remark:* As $N \to \infty$, $E_g$ equals the asymptotic typical minimum energy among $M = \gamma^N$ independent Gaussian draws.

## Depends on

- [Partition function of a finite canonical ensemble](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md)

## Proof depends on

None.

## Sources

- B. Derrida, "Random-energy model: An exactly solvable model of disordered systems", *Physical Review B* 24(5) (1981), 2613–2626, Sec. II (microcanonical entropy and density of states). <https://doi.org/10.1103/PhysRevB.24.2613>
- J. D. Bryngelson and P. G. Wolynes, "Spin glasses and the statistical mechanics of protein folding", *Proceedings of the National Academy of Sciences* 84(21) (1987), 7524–7528, Sec. "The Model". <https://doi.org/10.1073/pnas.84.21.7524>
