# Hill Asymptotic Rate for Variational Partial-Wave Expansions

For saturated variational partial-wave expansions of a two-electron atom, the energy increments satisfy $\Delta E_l=-A(l+\frac12)^{-4}-B(l+\frac12)^{-5}+O((l+\frac12)^{-6})$ with $A$ fixed by the coalescence values, so the truncation error is of order $L^{-3}$.

Let $H=-\frac12\Delta_1-\frac12\Delta_2-Z/r_1-Z/r_2+1/r_{12}$ with $Z>1$ act on singlet functions in $L^2(\mathbb{R}^6)$, and let $\Psi$ be the normalized $^1S$ ground state with energy $E$. Every $^1S$ function has a Legendre expansion $\Phi=\sum_l u_l(r_1,r_2)P_l(\cos\theta_{12})$. For $L\ge 0$ let

$$
E_L=\inf\Bigl\{\frac{\langle\Phi,H\Phi\rangle}{\langle\Phi,\Phi\rangle}:\ 0\ne\Phi=\sum_{l=0}^{L}u_lP_l\in H^1(\mathbb{R}^6)\ \text{singlet}\Bigr\},
$$

the energy of a calculation saturated (radially complete) in each angular momentum up to $L$, and put $\Delta E_l=E_l-E_{l-1}$ for $l\ge 1$. Since $\Psi$ is an $S$ state, $\Psi(x_1,x_2)$ depends only on $(r_1,r_2,r_{12})$; write $\Psi(r,r,0)$ for its value at $x_1=x_2$ with $|x_1|=r$.

Then $E_L$ decreases to $E$, and there is a real constant $B$ such that, as $l\to\infty$,

$$
\Delta E_l=-A\Bigl(l+\frac12\Bigr)^{-4}-B\Bigl(l+\frac12\Bigr)^{-5}+O\Bigl(\bigl(l+\tfrac12\bigr)^{-6}\Bigr),\qquad A=6\pi^2\int_0^\infty r^5\,|\Psi(r,r,0)|^2\,dr>0 .
$$

Consequently $E_L-E=\frac{A}{3}(L+1)^{-3}+O((L+1)^{-4})$.

## Context

Hill's analysis turned the Schwartz observation into error estimates for genuine variational calculations, showing that a fifth-power term appears beyond perturbation theory. It justifies the $L^{-3}$ extrapolation formulas used for correlation energies.

## Depends on

- [Schwartz Partial-Wave Convergence Theorem](schwartz-partial-wave-convergence.md)

## Proof depends on

- [Schwartz Partial-Wave Convergence Theorem](schwartz-partial-wave-convergence.md)

## Expansion

Monotonicity and convergence of $E_L$ follow from nested trial spaces whose union is dense in the singlet form domain. The rate comes from the Kato cusp $\Psi\approx\Psi(r,r,0)(1+\frac12r_{12})$: the Legendre coefficients of $r_{12}$ at $r_1\approx r_2$ decay like $l^{-2}$, and Rayleigh-Ritz error formulas express $\Delta E_l$ as a quadratic form in the missing partial wave, whose leading part integrates the coalescence density with weight $r^5$. The odd $(l+\frac12)^{-5}$ term arises from the coupling between the variational error and the second-order cusp structure, absent in pure second-order perturbation theory. The constant $A$ reduces to $\frac{45}{256}$ when $\Psi$ is replaced by the hydrogenic product, matching the Schwartz page. Prerequisites include the Legendre decomposition of the Coulomb Hamiltonian in the $S$ sector, the min-max principle for nested subspaces, the cusp and regularity theory of two-electron eigenfunctions, and uniform asymptotics for the resulting quadratic forms.

## Sources

- R. N. Hill, Rates of convergence and error estimation formulas for the Rayleigh-Ritz variational method, J. Chem. Phys. 83 (1985) 1173-1196. [doi:10.1063/1.449481](https://doi.org/10.1063/1.449481)
