# Lieb–Yau relativistic stability of matter and critical nuclear charge theorem

With relativistic electron kinetic energy, Coulomb matter is stable whenever the fine-structure constant is small enough and every nucleus satisfies $Z_k\alpha\le2/\pi$; if some $Z_k\alpha > 2/\pi$, even one electron and that nucleus have energy unbounded below.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$, in which the speed of light is $c=1/\alpha$, with $\alpha > 0$ the fine-structure constant. The relativistic kinetic energy of one electron is $T=\sqrt{-c^2\Delta+c^4}-c^2$, and its massless version is $T_0=c\sqrt{-\Delta}$, both defined by Fourier multiplication. Take $q=2$ spin states. For $N,K\ge1$, charges $Z_k > 0$ and distinct positions $R_k$, let $V_c$ be the full Coulomb energy (electron–electron, electron–nucleus and nucleus–nucleus terms) and

$$H^{\mathrm{rel}}_N=\sum_{i=1}^{N}T_i+V_c,\qquad H^{0}_N=\sum_{i=1}^{N}T_{0,i}+V_c=\frac1\alpha\Big(\sum_{i=1}^N\sqrt{-\Delta_i}+\alpha V_c\Big),$$

as quadratic forms on $L^2_{\mathrm{as}}((\mathbb R^3\times\{1,2\})^N)$ with clamped nuclei.

Theorem.

1. (Critical charge.) For $\lambda\ge0$, the one-body form $\sqrt{-\Delta}-\lambda/|x|$ on $L^2(\mathbb R^3)$ is nonnegative if $\lambda\le2/\pi$ and unbounded below if $\lambda > 2/\pi$.
2. (Stability.) If $\alpha\le1/94$ and $Z_k\alpha\le2/\pi$ for all $k$, then $H^0_N\ge0$ for all $N$, $K$ and positions, and therefore $H^{\mathrm{rel}}_N\ge H^0_N-Nc^2\ge-Nc^2$.
3. (Instability.) If $Z_k\alpha > 2/\pi$ for some $k$, then already for $N=1$ both $H^{0}_1$ and $H^{\mathrm{rel}}_1$ are unbounded below.

## Context

Graduate/research. Massless relativistic kinetic energy scales like Coulomb energy, so the energy is either nonnegative or $-\infty$. The constant $2/\pi$ is the sharp constant of Kato's inequality $\int|\xi||\hat f(\xi)|^2d\xi\ge\frac2\pi\int|f|^2/|x|$. Lieb and Yau also showed that relativistic matter is unstable when $\alpha$ is too large, whatever the nuclear charges.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Dyson–Lenard and Lieb–Thirring stability of matter theorem](dyson-lenard-lieb-thirring-stability-of-matter.md)

## Expansion

Part 1 is Kato's (Herbst's) inequality with sharp constant; it fails for larger $\lambda$ because trial functions concentrating at the origin realize the constant. Part 3 follows from part 1: take one electron with a trial function concentrating at the nucleus $R_k$; the other attractive nuclei only lower the energy, and the nuclear repulsion is a constant. Part 2 combines an electrostatic inequality that replaces the electron–nucleus attraction by a sum of one-body terms localized in the Voronoi cells of the nuclei, the sharp Kato inequality in each cell near its nucleus, and a relativistic Lieb–Thirring-type kinetic energy inequality away from the nuclei; the bound $T\ge T_0-c^2$ gives the massive case. Missing prerequisites: the sharp Kato inequality for $\sqrt{-\Delta}$, Voronoi-cell electrostatic inequalities, and a relativistic kinetic energy inequality for fermions.

## Sources

- Elliott H. Lieb and Horng-Tzer Yau, *The stability and instability of relativistic matter*, Communications in Mathematical Physics 118 (1988), no. 2, 177–213. <https://doi.org/10.1007/bf01218577>
- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2009. <https://doi.org/10.1017/cbo9780511819681>
