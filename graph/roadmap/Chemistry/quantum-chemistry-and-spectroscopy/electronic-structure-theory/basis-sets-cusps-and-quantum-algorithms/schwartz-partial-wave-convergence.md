# Schwartz Partial-Wave Convergence Theorem

In the $1/Z$ expansion of the helium-like ground state, the second-order energy splits into partial waves $e_l$ with $e_l=-\frac{45}{256}(l+\frac12)^{-4}+O((l+\frac12)^{-6})$, so angular truncation converges only algebraically because of the electron-electron cusp.

Scale lengths by $Z$ and energies by $Z^2$, so that the two-electron Hamiltonian is $H_0+\lambda V$ with $\lambda=1/Z$,

$$
H_0=-\tfrac12\Delta_1-\tfrac12\Delta_2-\frac{1}{r_1}-\frac{1}{r_2},\qquad V=\frac{1}{r_{12}},
$$

acting on $L^2(\mathbb{R}^6)$. The unperturbed ground state is $\psi_0=\pi^{-1}e^{-r_1-r_2}$ with $E_0=-1$, and $E_1=\langle\psi_0,V\psi_0\rangle=\frac58$. Let $\theta_{12}$ be the angle between $x_1$ and $x_2$ and use the Legendre expansion

$$
V=\sum_{l\ge 0}V_l,\qquad V_l=\frac{r_<^l}{r_>^{l+1}}P_l(\cos\theta_{12}).
$$

Let $\psi_1$ be the first-order function, the unique solution orthogonal to $\psi_0$ of $(H_0-E_0)\psi_1=-(V-E_1)\psi_0$; it decomposes as $\psi_1=\sum_l u_l(r_1,r_2)P_l(\cos\theta_{12})$, where $u_lP_l$ solves $(H_0-E_0)(u_lP_l)=-(V_l-\delta_{l0}E_1)\psi_0$. Define the partial-wave increments $e_l=\langle\psi_0,V_l\,u_lP_l\rangle$. Then $E_2=\sum_{l\ge 0}e_l$, each $e_l$ with $l\ge 1$ is negative, and as $l\to\infty$

$$
e_l=-\frac{45}{256}\Bigl(l+\frac12\Bigr)^{-4}+O\Bigl(\bigl(l+\tfrac12\bigr)^{-6}\Bigr).
$$

Consequently the truncation error satisfies $\sum_{l>L}e_l=-\frac{15}{256}(L+1)^{-3}+O((L+1)^{-5})$.

## Context

This was the first quantitative explanation of why configuration-interaction expansions in one-electron angular momentum converge slowly. It underlies inverse-power basis-set extrapolation in correlated quantum chemistry.

## Depends on

None.

## Proof depends on

None.

## Expansion

Because $H_0$ is invariant under simultaneous rotations of both electrons, the first-order equation decouples into radial problems for $u_l$, which can be solved in closed form for the hydrogenic $\psi_0$. The large-$l$ behavior comes from the region $r_1\approx r_2$: the cusp term $\frac12r_{12}\psi_0$ has Legendre coefficients decaying like $l^{-2}$, and the energy weight integrates $|\psi_0(r,r)|^2r^5$ against this kernel, producing $6\pi^2\int_0^\infty r^5\pi^{-2}e^{-4r}\,dr=\frac{45}{256}$. The midpoint Euler-Maclaurin formula converts the term asymptotics into the tail estimate with no $(L+1)^{-4}$ term. Prerequisites include the Legendre expansion of $1/r_{12}$, the reduction of $(H_0-E_0)^{-1}$ to radial Green functions in each partial wave, uniform asymptotics of the resulting radial integrals, and the midpoint summation error bound.

## Sources

- C. Schwartz, Importance of angular correlations between atomic electrons, Phys. Rev. 126 (1962) 1015-1019. [doi:10.1103/PhysRev.126.1015](https://doi.org/10.1103/PhysRev.126.1015)
