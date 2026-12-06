# Sub-exponential improved 1D area law for frustration-free systems

For a one-dimensional frustration-free nearest-neighbor Hamiltonian $H = \sum_{i=1}^{N-1} H_i$ with $\|H_i\| \le J$, local dimension $d \ge 2$, and unique ground state $|\Omega\rangle$ of spectral gap $\gamma > 0$, combining the detectability lemma with a Chebyshev-polynomial AGSP yields the polynomial-in-gap area law $S(\rho_A) \le O(1)\, X^3 \log^8 X$ where $X = (J \log d)/\gamma$.

Let $\mathcal{H} = (\mathbb{C}^d)^{\otimes N}$ ($N \ge 2$, $d \ge 2$) be a one-dimensional spin chain with a frustration-free nearest-neighbor Hamiltonian $H = \sum_{i=1}^{N-1} H_i$ ($H_i \ge 0$, $\|H_i\| \le J$) whose unique ground state $|\Omega\rangle$ satisfies $H_i |\Omega\rangle = 0$ for all $i$ and is separated from excited states by spectral gap $\gamma > 0$. Setting $X = \frac{J \log d}{\gamma} > 0$ (rescaling to projector form $H_Q = \sum_i Q_i$ gives gap $\varepsilon \ge \gamma / J > 0$), Arad–Landau–Vazirani (2012, Theorem I.1) proved that for every contiguous cut $A = \{1, \dots, k\}$ and $B = \{k+1, \dots, N\}$,

$$
S(\rho_A) \le O(1)\, X^3 \log^8 X, \qquad X = \frac{J \log d}{\gamma},
$$

an exponential improvement over Hastings's original $\exp(O((J/\gamma)\log d))$ scaling. (Subsequent RG/AGSP constructions also establish polynomial area laws for degenerate gapped ground spaces and low-density low-energy subspaces of general 1D Hamiltonians, Arad–Landau–Vazirani–Vidick 2017.)

## Proof sketch

Rescale to the frustration-free projector Hamiltonian $H_Q = \sum_{i=1}^{N-1} Q_i$ (which shares $|\Omega\rangle$ and has spectral gap $\varepsilon \ge \gamma / J > 0$) and form the $2$-layer even/odd detectability operator $D = P_{\mathrm{odd}} P_{\mathrm{even}}$ of the detectability lemma, which shrinks $\mathcal{G}^\perp$ by $(1 + \varepsilon/4)^{-1/2}$ (or ALV's 1D bound with exponent $2/3$). Instead of taking a naive power $D^m$ (whose Schmidt rank grows exponentially across the cut), Arad, Landau and Vazirani apply a degree-$q$ Chebyshev polynomial $T_q$ to a coarse-grained block detectability operator across a boundary buffer of width $\ell$ (Lemma III.5): the quadratic speedup of Chebyshev polynomials on $[-1, 1 - \varepsilon']$ gives squared shrinking $\Delta \approx e^{-c q \sqrt{\varepsilon'}}$ while the operator Schmidt rank across the cut grows only as $D \le d^{O(\ell + q / \ell)}$. Choosing $\ell$ and $q$ to satisfy $D \cdot \Delta \le 1/2$ and applying Corollary III.4 of the AGSP entanglement bound yields $S(\rho_A) \le O(\log D) = O(X^3 \log^8 X)$.

## Depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)
- [Detectability lemma for frustration-free local Hamiltonians](detectability-lemma-for-frustration-free-hamiltonians.md)
- [Approximate ground-state projector (AGSP) entanglement bound](approximate-ground-state-projector-and-entanglement-reduction.md)

## Proof depends on

- [Detectability lemma for frustration-free local Hamiltonians](detectability-lemma-for-frustration-free-hamiltonians.md)
- [Approximate ground-state projector (AGSP) entanglement bound](approximate-ground-state-projector-and-entanglement-reduction.md)

## Sources

- I. Arad, Z. Landau and U. Vazirani, *Improved one-dimensional area law for frustration-free systems*, Phys. Rev. B 85 (2012), 195145, Theorem I.1, Lemma III.5 and Corollary III.4 (arXiv:1111.2970v2). <https://doi.org/10.1103/PhysRevB.85.195145>
- I. Arad, Z. Landau, U. Vazirani and T. Vidick, *Rigorous RG algorithms and area laws for low energy eigenstates in 1D*, Commun. Math. Phys. 356 (2017), 65–105, Section 1. <https://doi.org/10.1007/s00220-017-2973-z>
