# Breit–Rabi formula for hyperfine Zeeman splitting of a $J = 1/2$ state

For an atomic level with electronic angular momentum $J = 1/2$ and nuclear spin $I > 0$ in an arbitrary magnetic field $B$, block diagonalization at fixed $m_F = m_I + m_J$ gives the exact Breit–Rabi eigenenergies interpolating between weak-field Zeeman and strong-field Paschen–Back regimes.

**Theorem (Breit–Rabi).** Let $J = 1/2$, nuclear spin $I \in \frac{1}{2}\mathbb{N}_{>0}$, hyperfine energy splitting $\Delta E_{\mathrm{hf}} = A_{\mathrm{hf}}(I + \frac{1}{2}) > 0$ (where $A_{\mathrm{hf}} > 0$ is the magnetic-dipole hyperfine constant, in units $\hbar = 1$), Bohr magneton $\mu_B > 0$, electronic and nuclear $g$-factors $g_J, g_I \in \mathbb{R}$, and magnetic field $B \in \mathbb{R}$. Consider the $2(2I + 1)$-dimensional hyperfine-Zeeman Hamiltonian

$$
H = A_{\mathrm{hf}}\,\mathbf{I}\cdot\mathbf{J} + \mu_B B\,(g_J J_z - g_I I_z),
$$

with dimensionless field parameter

$$
x = \frac{(g_J + g_I)\mu_B B}{\Delta E_{\mathrm{hf}}}.
$$

Because $F_z = I_z + J_z$ commutes with $H$, $H$ decouples into blocks labelled by $m_F \in \{-I - \frac{1}{2}, \dots, I + \frac{1}{2}\}$.

**1. Stretched states ($|m_F| = I + \frac{1}{2}$).** Each stretched block is one-dimensional ($m_I = \pm I$, $m_J = \pm\frac{1}{2}$) with exact energy

$$
E_{\pm\left(I + \frac{1}{2}\right)}(B) = \frac{I}{2I + 1}\Delta E_{\mathrm{hf}} \pm \mu_B B\left(\frac{1}{2}g_J - I g_I\right).
$$

**2. Coupled two-dimensional blocks ($|m_F| \le I - \frac{1}{2}$).** Each interior $m_F$ block is two-dimensional and has exact eigenvalues

$$
E_{F = I \pm \frac{1}{2},\,m_F}(B) = -\frac{\Delta E_{\mathrm{hf}}}{2(2I + 1)} - g_I\mu_B m_F B \pm \frac{\Delta E_{\mathrm{hf}}}{2}\sqrt{1 + \frac{4 m_F}{2I + 1}x + x^2}.
$$

As $x \to 0$ (weak field), this recovers linear hyperfine Zeeman splitting; as $|x| \to \infty$ (Paschen–Back limit), the square root approaches $|x| + \frac{2m_F}{2I+1}\operatorname{sgn}(x)$, decoupling $I_z$ and $J_z$.

## Context

Exact analytical benchmark for alkali ground states ($n^2 S_{1/2}$: hydrogen, rubidium, cesium) and atomic-clock Zeeman calibration across arbitrary magnetic field strengths.

## Depends on

- [Weak-field anomalous Zeeman splitting and Landé $g$-factor](anomalous-zeeman-effect-and-lande-g-factor.md)

## Proof depends on

- [Weak-field anomalous Zeeman splitting and Landé $g$-factor](anomalous-zeeman-effect-and-lande-g-factor.md)

## Expansion

Write $H$ in the uncoupled basis $|m_I, m_J = \pm\frac{1}{2}\rangle$ for fixed $m_F = m_I + m_J$ using $\mathbf{I}\cdot\mathbf{J} = I_z J_z + \frac{1}{2}(I_+ J_- + I_- J_+)$. The $2\times 2$ block for $|m_F| \le I - \frac{1}{2}$ has diagonal entries $m_I m_J A_{\mathrm{hf}} + \mu_B B(g_J m_J - g_I m_I)$ (with $m_J = \pm\frac{1}{2}$, $m_I = m_F - m_J$) and off-diagonal entry $\frac{1}{2}A_{\mathrm{hf}}\sqrt{(I + \frac{1}{2})^2 - m_F^2}$. Computing trace and determinant of this $2\times 2$ real symmetric matrix and substituting $A_{\mathrm{hf}} = \Delta E_{\mathrm{hf}}/(I + \frac{1}{2})$ yields the Breit–Rabi formula directly.

## Sources

- G. Breit and I. I. Rabi, "Measurement of Nuclear Spin", *Physical Review* 38, 2082–2083 (1931), [doi.org](https://doi.org/10.1103/PhysRev.38.2082.2).
- C. J. Foot, *Atomic Physics* (Oxford University Press, 2005), Section 6.3, Eq. (6.30), pp. 113–116.
- G. K. Woodgate, *Elementary Atomic Structure*, 2nd ed. (Oxford University Press, 1980), Chapter 9.
