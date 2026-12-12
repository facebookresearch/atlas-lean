# Kutzelnigg-Morgan Singlet and Triplet Convergence Rates

Second-order partial-wave increments of a singlet pair decay like $(l+\frac12)^{-4}$ and those of a triplet pair like $(l+\frac12)^{-6}$, so truncating after $L$ partial waves leaves errors of order $L^{-3}$ for singlets and $L^{-5}$ for triplets.

Work in the $Z$-scaled $1/Z$ expansion with $H_0=-\frac12\Delta_1-\frac12\Delta_2-r_1^{-1}-r_2^{-1}$ and $V=r_{12}^{-1}$. Fix $n\ge2$ and let $\varphi_a=\varphi_{1s}$ and $\varphi_b=\varphi_{ns}$ be the real normalized hydrogenic $s$ orbitals, with energies $\epsilon_a=-\frac12$ and $\epsilon_b=-\frac{1}{2n^2}$, put $E_0=\epsilon_a+\epsilon_b$ and

$$
\Phi_0^{\pm}=\frac{1}{\sqrt2}\bigl(\varphi_a(x_1)\varphi_b(x_2)\pm\varphi_b(x_1)\varphi_a(x_2)\bigr),
$$

the spatial parts of the $^1S$ $(+)$ and $^3S$ $(-)$ pair states. Let $\psi_1^{\pm}=\sum_lu_l^{\pm}P_l(\cos\theta_{12})$ be the first-order pair function, solving $(H_0-E_0)\psi_1^{\pm}=-(V-E_1^{\pm})\Phi_0^{\pm}$ orthogonally to $\Phi_0^{\pm}$ (for this pair $E_0<-\frac12$ is a simple eigenvalue of $H_0$ in each of the $^1S$ and $^3S$ sectors, below the continuum), and let $e_l^{\pm}=\langle\Phi_0^{\pm},V_l\,u_l^{\pm}P_l\rangle$ with $V_l=r_<^lr_>^{-l-1}P_l(\cos\theta_{12})$, so that $E_2^{\pm}=\sum_le_l^{\pm}$. Then there are constants $A^{\pm}$ with $A^{-}\ge 0$ such that, as $l\to\infty$,

$$
e_l^{+}=-A^{+}\Bigl(l+\frac12\Bigr)^{-4}+O\Bigl(\bigl(l+\tfrac12\bigr)^{-6}\Bigr),\qquad A^{+}=6\pi^2\int_0^\infty r^5\,|\Phi_0^{+}(r\omega,r\omega)|^2\,dr,
$$

$$
e_l^{-}=-A^{-}\Bigl(l+\frac12\Bigr)^{-6}+O\Bigl(\bigl(l+\tfrac12\bigr)^{-8}\Bigr),
$$

where $\omega$ is any unit vector and $A^-$ is determined by the gradient of $\Phi_0^-$ on the coalescence set $x_1=x_2$. Summing, $\sum_{l>L}e_l^{+}=-\frac{A^+}{3}(L+1)^{-3}+O((L+1)^{-5})$ and $\sum_{l>L}e_l^{-}=-\frac{A^-}{5}(L+1)^{-5}+O((L+1)^{-7})$.

## Context

The singlet-triplet dichotomy reflects that antisymmetric pair functions vanish at coalescence, so their leading singularity is one order weaker. These rates are the basis of two-point $L^{-3}$ extrapolation of correlation energies.

## Depends on

- [Schwartz Partial-Wave Convergence Theorem](schwartz-partial-wave-convergence.md)

## Proof depends on

- [Schwartz Partial-Wave Convergence Theorem](schwartz-partial-wave-convergence.md)

## Expansion

The proof expands the first-order equation near $x_1=x_2$: for the singlet the source $\Phi_0^+/r_{12}$ is nonzero at coalescence and forces the term $\frac12r_{12}\Phi_0^+$, whose Legendre coefficients produce the $(l+\frac12)^{-4}$ increments exactly as in the Schwartz case. For the triplet, $\Phi_0^-$ vanishes linearly at coalescence, so the leading singular term is of the form $r_{12}\,(x_1-x_2)\cdot w$ with $w$ proportional to the gradient of $\Phi_0^-$ there, homogeneous of degree two, and its partial-wave energy contributions decay two powers faster. The tail sums use the midpoint Euler-Maclaurin estimate, which cancels the next power. Prerequisites include the singular expansion of solutions of the first-order pair equation near coalescence, Legendre coefficient asymptotics of homogeneous singular kernels, and the summation lemma; the Schwartz page supplies the $1s^2$ instance $A^+=\frac{45}{256}$.

## Sources

- W. Kutzelnigg and J. D. Morgan III, Rates of convergence of the partial-wave expansions of atomic correlation energies, J. Chem. Phys. 96 (1992) 4484-4508. [doi:10.1063/1.462811](https://doi.org/10.1063/1.462811)
