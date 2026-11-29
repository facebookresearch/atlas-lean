# Ashtekar self-dual connection variables

**Definition.** On a spatial slice with densitized triad $\tilde E^a_i$, extrinsic curvature $K_a{}^i$ and triad spin connection $\Gamma_a{}^i$, Ashtekar's connection is the complex one-form $A_a{}^i = \Gamma_a{}^i + i K_a{}^i$ valued in the Lie algebra of $SU(2)$, taken as the configuration variable canonically conjugate to $\tilde E^a_i$.

**Definition.** Let $\Sigma$ be a three-manifold with a Riemannian metric $q_{ab} = e_a{}^i e_b{}^j \delta_{ij}$ given by a co-triad $e_a{}^i$ ($i = 1, 2, 3$), and let $K_{ab}$ be the extrinsic curvature of $\Sigma$ in a spacetime solving the Einstein equations.

1. The densitized triad is $\tilde E^a_i = \det(e)\, e^a{}_i$, with $e^a{}_i$ the inverse triad, and $K_a{}^i = K_{ab}\, e^{b i}$.
2. The spin connection $\Gamma_a{}^i$ is the unique solution of $\partial_{[a} e_{b]}{}^i + \epsilon^i{}_{jk}\, \Gamma_{[a}{}^j e_{b]}{}^k = 0$.
3. Ashtekar's self-dual connection is $A_a{}^i = \Gamma_a{}^i + i K_a{}^i$; for a real parameter $\gamma > 0$ (the Barbero–Immirzi parameter) the real connection is $A^{(\gamma)}{}_a{}^i = \Gamma_a{}^i + \gamma K_a{}^i$.
4. The canonical pair is $(A_a{}^i, \tilde E^b_j)$ with Poisson brackets $\{A_a{}^i(x), \tilde E^b_j(y)\} = \kappa\, \beta\, \delta_a{}^b \delta^i{}_j\, \delta^3(x, y)$ and $\{A, A\} = \{\tilde E, \tilde E\} = 0$, where $\beta = i$ for the self-dual connection, $\beta = \gamma$ for the real one, and $\kappa = 8\pi G$ up to the normalization of the action.

## Depends on

None.

## Proof depends on

None.

## Expansion

In these variables the constraints of vacuum general relativity are the Gauss constraint $\mathcal{D}_a \tilde E^a_i = 0$, the vector constraint and the scalar constraint; for the self-dual connection the scalar constraint becomes the polynomial $\epsilon^{ijk} \tilde E^a_i \tilde E^b_j F_{ab\,k} = 0$ (with zero cosmological constant), where $F$ is the curvature of $A$. The price is that Lorentzian gravity needs reality conditions on the complex variables, which is why loop quantum gravity uses the real Barbero–Immirzi form, in which the scalar constraint is no longer polynomial. The normalization factor in the bracket and the sign conventions for $K$ differ between sources. Holonomies of $A$ around loops give the loop variables of the [trace identity](sl2-trace-identity.md), and the fluxes of $\tilde E$ through surfaces give the [area operator](loop-quantum-gravity-area-spectrum.md).

## Sources

- A. Ashtekar, "New variables for classical and quantum gravity", Physical Review Letters 57 (1986), 2244–2247. https://doi.org/10.1103/PhysRevLett.57.2244
- C. Rovelli and L. Smolin, "Loop space representation of quantum general relativity", Nuclear Physics B 331 (1990), 80–152. https://doi.org/10.1016/0550-3213(90)90019-A
