# Mead-Truhlar Molecular Geometric Vector Potential

When a real adiabatic electronic wavefunction changes sign around loops of nuclear configurations, the Born-Oppenheimer nuclear problem with double-valued boundary conditions is unitarily equivalent to a single-valued problem with a pure-gauge vector potential of half-quantum flux.

Let $M\subset\mathbb{R}^n$ be open and connected (nuclear configurations with a seam of intersections removed), with mass-weighted coordinates $R$, and let $\phi_r(x;R)$ be a real, normalized electronic eigenfunction of a nondegenerate eigenvalue $U(R)$ of a time-reversal-invariant electronic Hamiltonian, depending smoothly on $R$ locally, which changes sign under continuation around a loop $\gamma$ exactly when $\gamma$ encircles the seam an odd number of times. Let $\theta$ be a smooth multivalued real function on $M$ whose increase around every loop $\gamma$ is $2\pi$ times the winding number of $\gamma$ about the seam, so that $\phi=e^{i\theta/2}\phi_r$ is single-valued. Set ($\hbar=1$)

$$
A(R)=i\langle\phi(R)|\nabla_R\phi(R)\rangle=-\tfrac12\nabla_R\theta(R),
$$

using $\langle\phi_r|\nabla\phi_r\rangle=0$. Then multiplication by $e^{-i\theta/2}$ maps sign-changing nuclear functions $\chi_{\mathrm{dv}}$ unitarily onto single-valued functions $\chi$ and conjugates $-\tfrac12\Delta_R+U+W$ into

$$
H_{\mathrm{sv}}=\tfrac12\left(-i\nabla_R-A\right)^2+U+W,\qquad W=\tfrac12\left(\langle\nabla\phi_r|\nabla\phi_r\rangle\right),
$$

where $W$ is the diagonal Born-Oppenheimer correction. The field $A$ is locally a gradient, so its curl vanishes on $M$, but $\oint_\gamma A\cdot dR=-\pi$ times the winding number: half a flux quantum. Consequently, for motion confined to a circle of radius $\rho>0$ about the seam with constant $U+W$, the eigenvalues are $(m+\tfrac12)^2/(2\rho^2)$, $m\in\mathbb{Z}$, so angular quantum numbers become half-integers.

## Context

This is the molecular Aharonov-Bohm effect: the geometric phase acquired around a conical intersection acts on nuclei like a magnetic flux line and shifts vibronic and reactive quantum numbers.

## Depends on

None.

## Proof depends on

None.

## Expansion

Compute $e^{-i\theta/2}(-i\nabla)e^{i\theta/2}=-i\nabla+\tfrac12\nabla\theta=-i\nabla-A$, which proves the unitary equivalence and preserves the domain map between sign-changing and single-valued functions. The vanishing of $\langle\phi_r|\nabla\phi_r\rangle$ follows by differentiating $\langle\phi_r|\phi_r\rangle=1$ for real $\phi_r$. The flux is the line integral of $-\tfrac12\nabla\theta$, equal to $-\tfrac12$ times the increase of $\theta$. The circle example reduces to $\tfrac12\rho^{-2}(-i\partial_\varphi+\tfrac12)^2$ on periodic functions. Prerequisites are smooth dependence of nondegenerate eigenvectors on parameters, covering-space description of double-valued functions, and self-adjointness of magnetic Schrodinger operators on non-simply-connected domains.

## Sources

- C. A. Mead, D. G. Truhlar, On the determination of Born-Oppenheimer nuclear motion wave functions including complications due to conical intersections and identical nuclei, J. Chem. Phys. 70, 2284-2296 (1979), [doi:10.1063/1.437734](https://doi.org/10.1063/1.437734)
- C. A. Mead, The molecular Aharonov-Bohm effect in bound states, Chem. Phys. 49, 23-32 (1980), [doi:10.1016/0301-0104(80)85035-X](https://doi.org/10.1016/0301-0104%2880%2985035-X)
