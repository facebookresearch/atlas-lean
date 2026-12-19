# Yeh-Hummer Finite-Size Correction to Diffusion Coefficients

In a cubic periodic box of side $L$, hydrodynamic coupling to periodic images lowers the self-diffusion coefficient to $D_{\mathrm{PBC}}=D_0-k_BT\xi/(6\pi\eta L)$ to leading order, where $\eta$ is the shear viscosity and $\xi\approx2.837297$ is the cubic-lattice constant of Hasimoto's periodic Stokes solution.

**The constant $\xi$.** For $L>0$ let $\psi_L$ be the $L$-periodic, zero-mean distributional solution of $-\Delta\psi_L=4\pi\bigl(\sum_{n\in\mathbb{Z}^3}\delta_{nL}-L^{-3}\bigr)$ on $\mathbb{R}^3$. The limit $\lim_{x\to0}\bigl(\psi_L(x)-1/|x|\bigr)$ exists and equals $-\xi/L$, where $\xi>0$ does not depend on $L$ and $\xi=2.837297\ldots$.

**Periodic Stokeslet.** Let $\eta>0$. For $F\in\mathbb{R}^3$ let $(u,p)$ be the $L$-periodic solution of

$$
-\eta\Delta u+\nabla p=F\Bigl(\sum_{n\in\mathbb{Z}^3}\delta_{nL}-L^{-3}\Bigr),\qquad\nabla\cdot u=0,
$$

normalized by $\int_{[0,L]^3}u=0$, and write $u(x)=G_L(x)F$.

**Theorem.** (a) *(Hasimoto.)* As $x\to0$,

$$
G_L(x)=\frac{1}{8\pi\eta}\Bigl(\frac{I}{|x|}+\frac{xx^{\mathsf T}}{|x|^3}\Bigr)-\frac{\xi}{6\pi\eta L}I+O\Bigl(\frac{|x|^2}{\eta L^3}\Bigr).
$$

(b) *(Mobility.)* For a rigid no-slip sphere of radius $a$ translating in a simple cubic array of its images, with $a/L\to0$, the translational mobility is

$$
\mu_{\mathrm{PBC}}=\frac{1}{6\pi\eta a}-\frac{\xi}{6\pi\eta L}+O\Bigl(\frac{a^2}{\eta L^3}\Bigr).
$$

(c) *(Diffusion.)* If the self-diffusion coefficient obeys the Stokes-Einstein relation $D=k_BT\mu$ in both the infinite system and the periodic system, with $D_0=k_BT/(6\pi\eta a)$, then

$$
D_{\mathrm{PBC}}=D_0-\frac{k_BT\xi}{6\pi\eta L}+O\Bigl(\frac{k_BTa^2}{\eta L^3}\Bigr),
$$

so that $D_0$ can be recovered from $D_{\mathrm{PBC}}$ and the viscosity measured in the same periodic box.

## Context

Self-diffusion coefficients from periodic molecular dynamics show a strong $1/L$ dependence. This correction, built on Hasimoto's periodic Stokes solution, is the standard way to extrapolate them to infinite system size. In the same study the shear viscosity showed no comparable leading $1/L$ dependence in simulation; that observation is empirical and is not part of the theorem.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the Oseen tensor as $(8\pi\eta)^{-1}(2I/|x|-\nabla\nabla|x|)$ and its periodic analogue as $(8\pi\eta)^{-1}(2I\psi_L-\nabla\nabla\chi_L)$ with $\Delta\chi_L=2\psi_L$. By cubic symmetry the regular part of $\nabla\nabla\chi_L$ at the origin is $\frac13\operatorname{tr}(\cdot)I=\frac23(-\xi/L)I$, so the regular part of $G_L$ is $(8\pi\eta)^{-1}\cdot\frac43\cdot(-\xi/L)I=-\xi I/(6\pi\eta L)$. Inversion symmetry kills the linear term. Part (b) follows from the method of reflections or from Hasimoto's drag expansion $F/(6\pi\eta aU)=(1-1.7601c^{1/3}+c+\dots)^{-1}$ with $c=\frac{4\pi}{3}(a/L)^3$, since $1.7601(4\pi/3)^{1/3}=\xi$. Prerequisites: Ewald-type representations of periodic Green functions of the Laplace and Stokes operators, the cubic lattice constant $\xi$ via an absolutely convergent Ewald sum, and the single-sphere Stokes problem with a periodic image field.

## Sources

- I.-C. Yeh, G. Hummer, System-size dependence of diffusion coefficients and viscosities from molecular dynamics simulations with periodic boundary conditions, J. Phys. Chem. B 108 (2004) 15873-15879. [doi:10.1021/jp0477147](https://doi.org/10.1021/jp0477147)
- B. Dunweg, K. Kremer, Molecular dynamics simulation of a polymer chain in solution, J. Chem. Phys. 99 (1993) 6983-6997. [doi:10.1063/1.465445](https://doi.org/10.1063/1.465445)
- H. Hasimoto, On the periodic fundamental solutions of the Stokes equations and their application to viscous flow past a cubic array of spheres, J. Fluid Mech. 5 (1959) 317-328. [doi:10.1017/S0022112059000222](https://doi.org/10.1017/S0022112059000222)
