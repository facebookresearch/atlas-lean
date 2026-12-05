# Weak-field anomalous Zeeman splitting and Landé $g$-factor

In a weak uniform magnetic field $B$, projecting the atomic magnetic interaction $H_Z = \frac{\mu_B B}{\hbar}(L_z + 2S_z)$ onto a fixed-$J$ multiplet ($J > 0$) yields equidistant Zeeman energy shifts $\Delta E_Z = \mu_B g_J M_J B$ governed by the Landé factor $g_J = 1 + \frac{J(J+1) + S(S+1) - L(L+1)}{2J(J+1)}$.

**Theorem.** Let $\hbar > 0$, Bohr magneton $\mu_B > 0$, and $B \in \mathbb{R}$. Consider an $LS$-coupled atomic multiplet $\mathcal{E}_{LSJ}$ spanned by the simultaneous orthonormal eigenstates $|L, S, J, M_J\rangle$ ($M_J \in \{-J, -J+1, \dots, J\}$) of $\mathbf{L}^2$, $\mathbf{S}^2$, $\mathbf{J}^2 = (\mathbf{L} + \mathbf{S})^2$, and $J_z = L_z + S_z$, with orbital integer $L \in \mathbb{N}$, spin $S \in \frac{1}{2}\mathbb{N}$, and total angular momentum $J \in \{|L - S|, |L - S| + 1, \dots, L + S\}$ satisfying $J > 0$. Take the electronic spin $g$-factor $g_s = 2$ (and orbital $g_L = 1$), so the Zeeman perturbation Hamiltonian is

$$
H_Z = \frac{\mu_B B}{\hbar}(g_L L_z + g_s S_z) = \frac{\mu_B B}{\hbar}(J_z + S_z).
$$

Assume the weak-field regime where $|\mu_B B|$ is much smaller than the fine-structure spin–orbit splitting between different $J$ levels, so degenerate first-order perturbation theory applies within $\mathcal{E}_{LSJ}$.

**1. Projection scalar and Landé $g$-factor.** By the Wigner–Eckart vector projection theorem on the irreducible $J$-multiplet, the projected operator $P_{LSJ} (\mathbf{L} + 2\mathbf{S}) P_{LSJ}$ equals $g_J\,\mathbf{J}$ with the **Landé $g$-factor**

$$
g_J = \frac{\langle \mathbf{J}\cdot(\mathbf{L} + 2\mathbf{S}) \rangle}{\hbar^2 J(J + 1)} = 1 + \frac{J(J + 1) + S(S + 1) - L(L + 1)}{2 J(J + 1)}.
$$

**2. First-order Zeeman energy shifts.** The states $|L, S, J, M_J\rangle$ diagonalize $P_{LSJ} H_Z P_{LSJ}$ with exact first-order energy shifts

$$
\Delta E_Z(L, S, J, M_J) = \mu_B\,g_J\,M_J\,B, \qquad M_J = -J, -J + 1, \dots, J.
$$

In particular, for spinless (singlet) states $S = 0$ ($J = L > 0$), $g_J = 1$ (normal Zeeman effect); for pure spin states $L = 0$ ($J = S > 0$), $g_J = 2$; and for a single-electron doublet $S = 1/2$, $J = L \pm 1/2$ ($J > 0$), $g_J = \frac{2J + 1}{2L + 1} = 1 \pm \frac{1}{2L + 1}$.

## Context

Classical atomic-spectroscopy result explaining anomalous multi-line Zeeman patterns from the mismatch $g_s = 2 \ne g_L = 1$. For $J = 0$ ($L = S$), the multiplet is one-dimensional with $M_J = 0$ and the first-order Zeeman shift vanishes identically.

## Depends on

- [Degenerate first-order Rayleigh–Schrödinger perturbation theory](degenerate-first-order-perturbation-theory.md)
- [Representation dimensions 2l + 1 for l = 0, 1/2, 1](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/angular-momentum-rep-dimensions.md)

## Proof depends on

- [Degenerate first-order Rayleigh–Schrödinger perturbation theory](degenerate-first-order-perturbation-theory.md)

## Expansion

By the vector projection theorem on the irreducible spin-$J$ multiplet ($J > 0$), $P_{LSJ}\mathbf{S}P_{LSJ} = c\,\mathbf{J}$ for a scalar $c$. Dotting both sides with $\mathbf{J}$ inside $\mathcal{E}_{LSJ}$ gives $\langle\mathbf{J}\cdot\mathbf{S}\rangle = c\,\hbar^2 J(J+1)$. Expanding $\mathbf{L}^2 = (\mathbf{J} - \mathbf{S})^2$ (using $\mathbf{J}\cdot\mathbf{S} = \mathbf{S}\cdot\mathbf{J}$) gives $2\mathbf{J}\cdot\mathbf{S} = J^2 + S^2 - L^2$ in operator form, yielding $c = \frac{J(J+1)+S(S+1)-L(L+1)}{2J(J+1)}$ and $g_J = 1 + c$.

## Sources

- A. Landé, "Termstruktur und Zeemaneffekt der Multipletts", *Zeitschrift für Physik* 15, 189–205 (1923), [doi.org](https://doi.org/10.1007/BF01330473).
- C. J. Foot, *Atomic Physics* (Oxford University Press, 2005), Section 5.5, Eqs. (5.20)–(5.23), pp. 86–89.
- J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed. (Cambridge University Press, 2020), Section 5.3, [doi.org](https://doi.org/10.1017/9781108587280).
