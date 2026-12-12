# Bloch Theorem on Absence of Persistent Current in the Ground State

In a lattice fermion system with local hopping and density interactions on a ring of length L, the ground-state or thermal-equilibrium expectation of the total current density is bounded by a constant over L, so it vanishes in the thermodynamic limit.

Let $L \ge 3$ and let $\Lambda_L = (\mathbb{Z}/L\mathbb{Z}) \times S$, where $S$ is a finite set labelling transverse positions, orbitals and spin, and write $x(r) \in \mathbb{Z}/L\mathbb{Z}$ for the ring coordinate of $r \in \Lambda_L$. For $r, r' \in \Lambda_L$ let $\Delta(r,r') \in \mathbb{Z}$ be the representative of $x(r) - x(r')$ of smallest absolute value. Consider fermions with creation and annihilation operators $c_r^{\dagger}, c_r$ on the Fock space over $\mathbb{C}^{\Lambda_L}$, with number operators $n_r = c_r^{\dagger}c_r$, and the Hamiltonian

$$
H = \sum_{r,r' \in \Lambda_L} t_{rr'}\,c_r^{\dagger}c_{r'} + W,
$$

where $t_{r'r} = \overline{t_{rr'}}$, $\lvert t_{rr'}\rvert \le \tau$, $t_{rr'} = 0$ unless $\lvert\Delta(r,r')\rvert \le R$ for a fixed range $R$ with $2R < L$, each $r$ has at most $K$ partners $r'$ with $t_{rr'} \ne 0$, and $W$ is any Hermitian operator commuting with every $n_r$ (on-site energies and arbitrary density–density interactions). For $\varphi \in \mathbb{R}$ let $H(\varphi)$ be obtained by replacing $t_{rr'}$ with $t_{rr'}e^{i\varphi\Delta(r,r')/L}$, and define the total current along the ring

$$
\mathcal{J} = L\,\frac{d H(\varphi)}{d\varphi}\Big\vert_{\varphi = 0} = \sum_{r,r'} i\,\Delta(r,r')\,t_{rr'}\,c_r^{\dagger}c_{r'} .
$$

Then for every normalized ground state $\Psi$ of $H$,

$$
\frac{\lvert\langle\Psi\vert\mathcal{J}\vert\Psi\rangle\rvert}{\lvert\Lambda_L\rvert} \le \frac{\pi K\tau R^2}{L},
$$

and the same bound holds for the Gibbs state $\langle\cdot\rangle_\beta = \operatorname{Tr}(e^{-\beta H}\,\cdot)/\operatorname{Tr}e^{-\beta H}$ at every inverse temperature $\beta > 0$. In particular the equilibrium current density tends to zero as $L \to \infty$ at fixed $S$, $K$, $\tau$ and $R$.

## Context

Bloch's theorem rules out spontaneous bulk currents in equilibrium, which excluded early explanations of superconductivity based on current-carrying ground states and constrains proposed loop-current and time-crystal phases. Watanabe gave rigorous formulations for general lattice models; the bound stated here requires neither time-reversal symmetry nor a spectral gap.

## Depends on

None.

## Proof depends on

None.

## Expansion

The twist $U = \exp\big(2\pi i\sum_r x(r)n_r/L\big)$, with $x(r) \in \{0,\dots,L-1\}$, is well defined and commutes with $W$, and since $x(r) - x(r') \equiv \Delta(r,r') \pmod L$ it conjugates $H$ to $H(\pm 2\pi)$, so $H(\pm 2\pi)$ has the same ground-state energy $E_0$ as $H$. Taylor's theorem gives $H(\pm 2\pi) = H \pm \frac{2\pi}{L}\mathcal{J} + R_{\pm}$ with $\lVert R_{\pm}\rVert \le \frac{(2\pi)^2}{2}\sup_\varphi\lVert H''(\varphi)\rVert \le 2\pi^2 K\tau R^2\lvert\Lambda_L\rvert/L^2$, using $\lVert c_r^{\dagger}c_{r'}\rVert \le 1$. The variational principle $E_0 \le \langle\Psi\vert H(\pm 2\pi)\vert\Psi\rangle$ then yields $\mp\frac{2\pi}{L}\langle\mathcal{J}\rangle \le 2\pi^2K\tau R^2\lvert\Lambda_L\rvert/L^2$. For the Gibbs state the same argument applies to the free energy $-\beta^{-1}\ln\operatorname{Tr}e^{-\beta H(\varphi)}$ via the Gibbs variational principle. Prerequisites include the finite-dimensional CAR algebra, unitary conjugation of quadratic terms by the twist, operator-valued Taylor estimates, and the Gibbs variational principle.

## Sources

- [D. Bohm, Note on a theorem of Bloch concerning possible causes of superconductivity, Phys. Rev. 75 (1949), 502–504.](https://doi.org/10.1103/PhysRev.75.502)
- [H. Watanabe, Bloch theorem in the presence of an additional conserved charge, Phys. Rev. Research 4 (2022), 013043.](https://doi.org/10.1103/PhysRevResearch.4.013043)
