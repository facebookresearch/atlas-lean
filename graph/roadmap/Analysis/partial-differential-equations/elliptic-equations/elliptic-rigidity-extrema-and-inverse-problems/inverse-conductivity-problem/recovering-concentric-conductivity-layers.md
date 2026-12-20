# Recovering concentric conductivity layers from sparse angular boundary measurements

On the unit disk suppose the isotropic conductivity is $\sigma_j>0$ for $R_{j-1}<r<R_j$, where $0=R_0<R_1<\cdots<R_m=1$. The number of regions, their conductivities and all the interior radii are unknown. Merge adjacent regions of equal conductivity, so that $\sigma_j\ne\sigma_{j-1}$ for $j\ge2$. For each positive integer $n$, the Dirichlet-to-Neumann map sends $\cos(n\theta)$ to $\lambda_n\cos(n\theta)$, with boundary currents taken outward and per unit arc length. Exact values of $\lambda_n$ on **any unbounded set** of positive integers determine all the merged regions, up to the irrelevant values on the interface circles.

Here is the reconstruction. Write $Y_j(n)$ for $R_j/n$ times the eigenvalue of $\cos(n\theta)$ under the Dirichlet-to-Neumann map of the subdisk $r<R_j$ with the restricted conductivity, under the same conventions. Start with $R_m=1$ and $Y_m(n)=\lambda_n/n$. At the current outer radius $R_j$ compute, along the given mode set,

$$
 \sigma_j=\lim_{n\to\infty}Y_j(n),\qquad D_j(n)=\frac{\sigma_j-Y_j(n)}{\sigma_j+Y_j(n)}.
$$

If all the sampled $D_j(n)$ vanish, the remaining subdisk is homogeneous. Otherwise the next interface and conductivity contrast satisfy

$$
 q_j=\lim_{n\to\infty}|D_j(n)|^{1/(2n)}=\frac{R_{j-1}}{R_j},\qquad
 d_j=\lim_{n\to\infty}q_j^{-2n}D_j(n)=\frac{\sigma_j-\sigma_{j-1}}{\sigma_j+\sigma_{j-1}}.
$$

Thus $R_{j-1}=q_jR_j$ and $\sigma_{j-1}=\sigma_j(1-d_j)/(1+d_j)$. Remove this shell by setting $z_n=q_j^{-2n}D_j(n)$ and using $Y_{j-1}(n)=\sigma_j(1-z_n)/(1+z_n)$ on the **same** sampled modes. The stopping test uses the whole given mode set, not a single vanishing measurement.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)

## Proof depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md)
- [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map](dtn-map-symmetry-and-monotonicity.md)

## Related topics

- [Astala–Päivärinta global uniqueness for bounded planar conductivities](astala-paivarinta-bounded-planar-uniqueness.md): gives global planar uniqueness from the full map for rough conductivities, whereas the present formulas use a restricted class and only selected modal eigenvalues.

## Expansion

A good expansion links:

- A layered radial profile $v(r)\cos(n\theta)$, built from $r^{\pm n}$ with only the $r^n$ term in the core, $v(\rho)=1$ and continuous $v$ and continuous flux $\sigma v'$ across each interface, is a weak solution, and the Dirichlet-to-Neumann map sends $\cos(n\theta)$ to $\sigma_kv'(\rho^-)/v(\rho)$ times $\cos(n\theta)$ (no page yet).
- The layer-stripping recursion $Y_j(n)=\sigma_j(1-q_j^{2n}b_j(n))/(1+q_j^{2n}b_j(n))$ with $b_j(n)=(\sigma_j-Y_{j-1}(n))/(\sigma_j+Y_{j-1}(n))$ (no page yet).
- Lipschitz functions on a closed disk lie in $H^1$ with weak gradient equal to the classical one almost everywhere (no page yet).
- The trace theorem for $H^1$ of a disk and density of smooth functions in $H^1$ (no page yet).
- [Weak solvability of the isotropic conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md)
- [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map](dtn-map-symmetry-and-monotonicity.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.8)–(6.4.10), printed p. 227 and the opening of p. 228, for the separation of the Laplace equation in polar coordinates into angular modes $\cos(n\theta)$ with radial factors $r^{\pm n}$, the setting of the statement's modes. The main result is derived here.
