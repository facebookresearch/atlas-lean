# Accelerated Partial-Wave Convergence with Linear r12 Terms

Adding the cusp-satisfying term $\frac12r_{12}\Phi_0$ to a singlet first-order pair function makes the remaining partial-wave increments decay like $(l+\frac12)^{-8}$, so the truncation error after $L$ partial waves drops from order $L^{-3}$ to order $L^{-7}$.

Use the $Z$-scaled helium-like ground-state setting: $H_0=-\frac12\Delta_1-\frac12\Delta_2-r_1^{-1}-r_2^{-1}$, $\Phi_0=\pi^{-1}e^{-r_1-r_2}$, $E_0=-1$, $V=r_{12}^{-1}$, $E_1=\frac58$, and let $\psi_1$ be the first-order function orthogonal to $\Phi_0$. Write

$$
\psi_1=\tfrac12r_{12}\Phi_0+\chi,\qquad \chi=\sum_{l\ge0}\chi_l(r_1,r_2)P_l(\cos\theta_{12}),
$$

and consider the Hylleraas functional $J[\phi]=\langle\phi,(H_0-E_0)\phi\rangle+2\langle\phi,(V-E_1)\Phi_0\rangle$, whose minimum over $\phi$ orthogonal to $\Phi_0$ is $E_2$. For $L\ge0$ let $J_L$ be the minimum of $J$ over trial functions $\phi=\frac12r_{12}\Phi_0+\sum_{l\le L}v_lP_l$, with the $v_l$ ranging over radial functions for which $\phi$ lies in the form domain and is orthogonal to $\Phi_0$. Then

$$
J_L-E_2=\sum_{l>L}\varepsilon_l,\qquad \varepsilon_l=\langle\chi_lP_l,(H_0-E_0)\,\chi_lP_l\rangle\ge0,
$$

and there is a constant $C$ with $\varepsilon_l\le C(l+\frac12)^{-8}$ for all $l\ge1$. Consequently $0\le J_L-E_2\le C'(L+1)^{-7}$ for a constant $C'$, compared with truncation errors of exact order $(L+1)^{-3}$ when the $r_{12}$ term is omitted.

## Context

This is the mathematical basis of explicitly correlated R12 and F12 methods, which recover basis-set-limit correlation energies with far smaller angular expansions. The closed-form $r_{12}$ term resums the slowly convergent tail of partial-wave amplitudes.

## Depends on

- [Kutzelnigg-Morgan Singlet and Triplet Convergence Rates](kutzelnigg-morgan-convergence-rates.md)

## Proof depends on

- [Kutzelnigg-Morgan Singlet and Triplet Convergence Rates](kutzelnigg-morgan-convergence-rates.md)

## Expansion

Since $H_0$ is block diagonal in the Legendre index on $S$ functions, the minimizer of $J$ over the truncated space is $\frac12r_{12}\Phi_0+\sum_{l\le L}\chi_lP_l$, and the error is the omitted quadratic form, giving the identity for $J_L-E_2$. A direct computation gives $(H_0-E_0)(\frac12r_{12}\Phi_0)=-\Phi_0/r_{12}-\frac12\hat r_{12}\cdot(\nabla_1-\nabla_2)\Phi_0$, so $\chi$ solves $(H_0-E_0)\chi=E_1\Phi_0+\frac12\hat r_{12}\cdot(\nabla_1-\nabla_2)\Phi_0$. For the symmetric $\Phi_0$ the vector $(\nabla_1-\nabla_2)\Phi_0$ vanishes on $x_1=x_2$, so the source is $O(r_{12})$ and $\chi$ has singular terms only of homogeneous degree three, whose partial-wave energies decay as $(l+\frac12)^{-8}$. The required prerequisites are the block structure of $H_0$, the commutator computation, elliptic regularity near coalescence, and Legendre asymptotics for degree-three singular kernels.

## Sources

- W. Kutzelnigg, r12-Dependent terms in the wave function as closed sums of partial wave amplitudes for large l, Theor. Chim. Acta 68 (1985) 445-469. [doi:10.1007/BF00527669](https://doi.org/10.1007/BF00527669)
- W. Kutzelnigg and J. D. Morgan III, Rates of convergence of the partial-wave expansions of atomic correlation energies, J. Chem. Phys. 96 (1992) 4484-4508. [doi:10.1063/1.462811](https://doi.org/10.1063/1.462811)
