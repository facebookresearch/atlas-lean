# Ashtekar self-dual connection variables

**Definition.** On a spatial slice with densitized triad $\tilde E^a_i$, extrinsic curvature $K_a{}^i$ and triad spin connection $\Gamma_a{}^i$, Ashtekar's connection is the complex one-form $A_a{}^i = \Gamma_a{}^i + i K_a{}^i$ valued in the complexified Lie algebra $\mathfrak{su}(2)_{\mathbb{C}} \cong \mathfrak{sl}(2, \mathbb{C})$, taken as the configuration variable canonically conjugate to $\tilde E^a_i$.

**Definition.** On an oriented three-manifold $\Sigma$, choose a positively oriented co-triad $e_a{}^i$ ($i=1,2,3$) with metric $q_{ab}=e_a{}^i e_b{}^j\delta_{ij}$ and extrinsic-curvature data $K_{ab}=K_{ba}$. These are kinematical phase-space variables; no solution of the field equations is assumed.

1. The densitized triad is $\tilde E^a_i = \det(e)\, e^a{}_i$, where $\det(e)=\sqrt{\det q}>0$ in oriented coordinates and $e^a{}_i$ is the inverse triad, and $K_a{}^i = K_{ab}\, e^{b i}$.
2. The spin connection $\Gamma_a{}^i$ is the unique solution of $\partial_{[a} e_{b]}{}^i + \epsilon^i{}_{jk}\, \Gamma_{[a}{}^j e_{b]}{}^k = 0$.
3. Ashtekar's self-dual connection is $A_a{}^i = \Gamma_a{}^i + i K_a{}^i$, valued in $\mathfrak{su}(2)_{\mathbb{C}}$; for a real parameter $\gamma > 0$ (the Barbero–Immirzi parameter) the real connection $A^{(\gamma)}{}_a{}^i = \Gamma_a{}^i + \gamma K_a{}^i$ is $\mathfrak{su}(2)$-valued.
4. With the action normalized by the factor $1/(16\pi G)$ (units $c = 1$; the self-dual action for $\beta = i$, the Holst action for $\beta = \gamma$), the canonical pair $(A_a{}^i, \tilde E^b_j)$ has Poisson brackets $\{A_a{}^i(x), \tilde E^b_j(y)\} = 8\pi G\, \beta\, \delta_a{}^b \delta^i{}_j\, \delta^3(x, y)$ and $\{A, A\} = \{\tilde E, \tilde E\} = 0$, where $\beta = i$ for the self-dual connection and $\beta = \gamma$ for the real one.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node is to be broken down. Its definition needs pages for: spacelike hypersurfaces with their induced metric and extrinsic curvature; triads and the spin connection of a Riemannian three-metric; and the canonical (ADM) phase space of general relativity with its Poisson bracket and constraints.

In these variables the constraints of vacuum general relativity are the Gauss constraint $\mathcal{D}_a \tilde E^a_i = 0$, the vector constraint and the scalar constraint; for the self-dual connection the scalar constraint becomes the polynomial $\epsilon^{ijk} \tilde E^a_i \tilde E^b_j F_{ab\,k} = 0$ (with zero cosmological constant), where $F$ is the curvature of $A$. The price is that Lorentzian gravity needs reality conditions on the complex variables, which is why loop quantum gravity uses the real Barbero–Immirzi form, in which the scalar constraint contains an additional term. For nondegenerate triads Barbero shows that multiplying the constraint by $(\det\tilde E)^2$ gives a polynomial form; it is not the simple self-dual polynomial above. Sign conventions for $K$ and for the self-dual projection differ between sources (some write $-i$ for $i$); this page fixes the factor $8\pi G\beta$, on which the [area spectrum](loop-quantum-gravity-area-spectrum.md) depends. Holonomies of $A$ around loops give the loop variables of the [trace identity](sl2-trace-identity.md), and the fluxes of $\tilde E$ through surfaces give the [area operator](loop-quantum-gravity-area-spectrum.md).

## Sources

- A. Ashtekar, "New variables for classical and quantum gravity", Physical Review Letters 57 (1986), 2244–2247. https://doi.org/10.1103/PhysRevLett.57.2244
- J. F. Barbero G., "Real Ashtekar variables for Lorentzian signature space-times", Physical Review D 51 (1995), 5507–5510; [arXiv:gr-qc/9410014v1](https://arxiv.org/abs/gr-qc/9410014v1), Eq. (8) and the paragraph following Eq. (14) (densitizing the real scalar constraint for nondegenerate triads). https://doi.org/10.1103/PhysRevD.51.5507
- G. Immirzi, "Real and complex connections for canonical gravity", Classical and Quantum Gravity 14 (1997), L177–L181; [arXiv:gr-qc/9612030v1](https://arxiv.org/abs/gr-qc/9612030v1), Eqs. (7) and (9), with $\beta=i$ for the self-dual choice. https://doi.org/10.1088/0264-9381/14/10/002
- C. Rovelli and L. Smolin, "Loop space representation of quantum general relativity", Nuclear Physics B 331 (1990), 80–152. https://doi.org/10.1016/0550-3213(90)90019-A
- A. Ashtekar and J. Lewandowski, "Background independent quantum gravity: a status report", Classical and Quantum Gravity 21 (2004), R53–R152; arXiv:gr-qc/0404018v2, §II.C, Eqs. (2.17)–(2.21) (spin connection, extrinsic curvature, and $\tilde E=8\pi G\gamma P$); Eq. (2.26) gives the unit bracket with $P$, hence the stated real bracket with $\tilde E$. https://doi.org/10.1088/0264-9381/21/15/R01
