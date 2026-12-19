# Tightly coupled periodic stepping molecular motor

For a tightly coupled $N$-state periodic Markov stepping motor of step size $d > 0$ fueled by chemical free energy $\Delta\mu > 0$ against external load $F$, local detailed balance determines the exact Derrida drift velocity $v(F)$, proves the thermodynamic stall force $F_{\mathrm{stall}} = \Delta\mu / d$, and bounds the single-state randomness parameter below by $1$.

**Setting.** Consider a continuous-time Markov chain on $\mathbb{Z}$ with $N \ge 1$ periodic internal mechanochemical states per physical step of length $d > 0$. From state $j \in \{0, \dots, N-1\}$ (taken modulo $N$), the motor steps forward $j \to j + 1$ at rate $u_j(F) > 0$ and backward $j \to j - 1$ at rate $w_j(F) > 0$. Assume **tight coupling** and **local detailed balance** at temperature $T > 0$ ($\beta = (k_B T)^{-1}$):

$$\prod_{j=0}^{N-1} \frac{u_j(F)}{w_j(F)} = \exp\!\bigl(\beta(\Delta\mu - F d)\bigr),$$

where $\Delta\mu > 0$ is the chemical free energy consumed per forward step of length $d$.

**Theorem (Fisher–Kolomeisky–Derrida stepping motor).** For every load $F$ the internal state has a stationary law: $p = (p_0, \dots, p_{N-1})$ with $p_j \ge 0$, $\sum_j p_j = 1$ and $p_{j-1} u_{j-1}(F) + p_{j+1} w_{j+1}(F) = p_j \bigl(u_j(F) + w_j(F)\bigr)$ for every $j$ (indices modulo $N$; both jump directions count even when their targets coincide modulo $N$). Define the state resistance weights (indices modulo $N$)

$$r_j(F) = \frac{1}{u_j(F)} \left(1 + \sum_{k=1}^{N-1} \prod_{i=1}^{k} \frac{w_{j+i}(F)}{u_{j+i}(F)}\right),$$

their partition function $Z(F) = \sum_{j=0}^{N-1} e^{-E_j}$ for the auxiliary energies $E_j = -\log r_j(F)$ at inverse temperature $1$, and the velocity of a law $p$ as the $p$-mean $v = \sum_{j=0}^{N-1} p_j \bigl[u_j(F)\,(x_{j+1} - x_j) + w_j(F)\,(x_{j-1} - x_j)\bigr]$ of the generator applied to the position $x_z = d z / N$ of lattice site $z$. Every stationary law $p$ satisfies:

1. **Stationary law:** $r_j(F) > 0$ for every $j$, $Z(F) = \sum_{j=0}^{N-1} r_j(F) > 0$, and $p_j = r_j(F) / Z(F)$ for every $j$.
2. **Exact drift velocity:**

$$v(F) = \frac{d\,\bigl(1 - e^{-\beta(\Delta\mu - F d)}\bigr)}{\sum_{j=0}^{N-1} r_j(F)}.$$

3. **Stall force:** $v(F) > 0$ if and only if $F < F_{\mathrm{stall}} := \Delta\mu / d$, $v(F) = 0$ if and only if $F = F_{\mathrm{stall}}$, and $v(F) < 0$ if and only if $F > F_{\mathrm{stall}}$.
4. **Single-state randomness and efficiency:** For $N = 1$ (with $u_0(F)/w_0(F) = e^{\beta(\Delta\mu - Fd)}$), $v(F) = d(u_0 - w_0)$, and the effective diffusivity $D_{\mathrm{eff}}(F) = \frac{1}{2} \Lambda''(0)$, half the second derivative at $q = 0$ of the displacement cumulant generating rate $\Lambda(q) = u_0(F)\,(e^{dq} - 1) + w_0(F)\,(e^{-dq} - 1)$, is $\frac{1}{2} d^2 (u_0 + w_0)$; for every $F < F_{\mathrm{stall}}$ the **randomness parameter** satisfies

$$r(F) = \frac{2 D_{\mathrm{eff}}(F)}{d\, v(F)} = \coth\!\left(\frac{\beta(\Delta\mu - F d)}{2}\right) > 1,$$

and for $0 < F < F_{\mathrm{stall}}$ the thermodynamic mechanical efficiency is $\eta(F) = F v(F) / (\Delta\mu\, v(F) / d) = F d / \Delta\mu < 1$.

## Expansion

Statement prerequisites:

- [Partition function of a finite canonical ensemble](../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md)

Proof prerequisites:

- [Partition function of a finite canonical ensemble](../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md)

## Sources

- B. Derrida, "Velocity and diffusion constant of a periodic one-dimensional hopping model", *Journal of Statistical Physics* 31(3) (1983), 433–450, Sec. 2 (exact steady velocity of a periodic hopping chain). <https://doi.org/10.1007/BF01019492>
- M. E. Fisher and A. B. Kolomeisky, "The force exerted by a molecular motor", *Proceedings of the National Academy of Sciences* 96(12) (1999), 6597–6602, Eqs. (1)–(9); the load and stall results are Eqs. (16)–(19) and (A1)–(A2). <https://doi.org/10.1073/pnas.96.12.6597>
