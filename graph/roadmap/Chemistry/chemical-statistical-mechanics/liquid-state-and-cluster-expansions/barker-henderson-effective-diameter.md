# Barker-Henderson Effective Hard-Sphere Diameter

In the blip-function expansion of a steeply repulsive fluid about hard spheres, the Barker-Henderson diameter $d=\int_0^\sigma(1-e^{-\beta\phi(r)})\,dr$ makes the integrated blip vanish, so the first-order free-energy correction is of second order in the softness.

Let $\beta>0$, $\rho>0$, and let $\phi:(0,\infty)\to[0,+\infty]$ be a repulsive pair potential in $\mathbb{R}^3$ such that $e_0(r)=e^{-\beta\phi(r)}$ is nondecreasing, $e_0(r)=0$ for $0<r\le r_-$ and $e_0(r)=1$ for $r\ge\sigma$, where $0<r_-<\sigma$; the softness is $\xi=\sigma-r_-$. For $d>0$ let $e_d(r)=\Theta(r-d)$ be the hard-sphere Boltzmann factor, $\Delta e=e_0-e_d$ the blip function, and $y_d$ the cavity distribution function of the hard-sphere fluid of diameter $d$ at density $\rho$. Let $A[e]$ denote the canonical Helmholtz free energy as a functional of the pair Boltzmann factor.

**Theorem.** (i) The first-order term of the expansion of $A$ about $e_d$ is

$$
\frac{d}{dt}\Bigl|_{t=0}\frac{\beta A[e_d+t\Delta e]}{N}=-2\pi\rho\int_0^\infty r^2y_d(r)\,\Delta e(r)\,dr .
$$

(ii) The choice

$$
d_{\mathrm{BH}}=\int_0^\sigma\bigl(1-e^{-\beta\phi(r)}\bigr)\,dr
$$

lies in $[r_-,\sigma]$ and is the unique $d$ with $\int_0^\infty\Delta e(r)\,dr=0$. (iii) If $r^2y_{d}(r)$ is Lipschitz on $[r_-,\sigma]$ with constant $K$, then for $d=d_{\mathrm{BH}}$ the first-order term in (i) has absolute value at most $2\pi\rho K\xi^2$, whereas for a general $d\in[r_-,\sigma]$ it is only $O(\xi)$. The term vanishes exactly if and only if $\int_0^\infty r^2y_d(r)\Delta e(r)\,dr=0$, which is the Weeks-Chandler-Andersen condition.

## Context

The effective diameter maps soft repulsive fluids, such as Lennard-Jones cores, onto the hard-sphere fluid, and it is the reference step of the most successful perturbation theories of simple liquids. It explains why liquid structure is dominated by packing of repulsive cores.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) uses the exact functional derivative $\delta(\beta A)/\delta e(\mathbf r)=-\tfrac{\rho^2V}{2}y(\mathbf r)$, valid because $y=g/e$ is the regular cavity function, together with the radial form of the integral. For (ii), $\int_0^\infty\Delta e\,dr=\int_0^\sigma(1-e^{-\beta\phi})\,dr-d$ after splitting at $d$, and monotonicity of $e_0$ places $d_{\mathrm{BH}}$ in $[r_-,\sigma]$. For (iii), subtract the vanishing term $d^2y_d(d)\int\Delta e\,dr$ and bound $|r^2y_d(r)-d^2y_d(d)|\le K|r-d|\le K\xi$ on the support of $\Delta e$, which has length at most $\xi$ with $|\Delta e|\le1$. Prerequisites include the functional derivative of the free energy with respect to the Boltzmann factor, regularity of the hard-sphere cavity function near contact, and the elementary estimates; control of the second-order blip term is a further step not claimed here.

## Sources

- [J. A. Barker and D. Henderson, Perturbation theory and equation of state for fluids. II. A successful theory of liquids, J. Chem. Phys. 47 (1967) 4714-4721](https://doi.org/10.1063/1.1701689)
- [J. D. Weeks, D. Chandler and H. C. Andersen, Role of repulsive forces in determining the equilibrium structure of simple liquids, J. Chem. Phys. 54 (1971) 5237-5247](https://doi.org/10.1063/1.1674820)
