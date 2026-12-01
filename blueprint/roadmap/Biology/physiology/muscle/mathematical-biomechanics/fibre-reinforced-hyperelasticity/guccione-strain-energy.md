# Guccione strain energy

The **Guccione strain energy** is a transversely isotropic constitutive law for incompressible passive myocardium. At
each point, take a local orthonormal frame $\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3$ with the fibre direction along
$\mathbf{e}_1$. Let $E_{ij}$ be the components in that frame of the Green–Lagrange strain
$\mathbf{E} = \tfrac{1}{2} ( \mathbf{F}^{\mathrm{T}} \mathbf{F} - \mathbf{I} )$. With material parameters $C$, $b_f$, $b_t$ and $b_{fs}$, the
strain energy is

$$W = \frac{C}{2} \bigl( e^{Q} - 1 \bigr),$$

$$Q = b_f E_{11}^2 + b_t \bigl( E_{22}^2 + E_{33}^2 + E_{23}^2 + E_{32}^2 \bigr) + b_{fs} \bigl( E_{12}^2 + E_{21}^2 + E_{13}^2 + E_{31}^2 \bigr).$$

The material is fully incompressible, $J = \det \mathbf{F} = 1$. The energy gives only the elastic contribution
$\mathbf{T}_W = \partial W / \partial \mathbf{E}$ to the second Piola–Kirchhoff stress
$\mathbf{T} = J \mathbf{F}^{-1} \boldsymbol{\sigma} \mathbf{F}^{-\mathrm{T}}$; it is not the full constrained stress. The source
prints $\mathbf{T} = \partial W / \partial \mathbf{E}$ under the constraint, without a multiplier, and leaves the
enforcement of the constraint to the numerical method. In a Lagrange-multiplier implementation the constrained stress is
$\mathbf{T} = \mathbf{T}_W - p \, \mathbf{C}^{-1}$, with $p$ the multiplier; this form is derived on this page, not stated by
the source.

## Depends on

- [Strain invariants of a fibre-reinforced solid](strain-invariants-of-a-fibre-reinforced-solid.md), for $\mathbf{F}$, $\mathbf{C}$ and $J$
- [Hyperelastic material](hyperelastic-material.md), for stress derived from a strain energy

## Proof depends on

## Sources

- S. Land et al., "Verification of cardiac mechanics software: benchmark problems and solutions for testing active and passive material behaviour", *Proceedings of the Royal Society A* 471 (2015), 20150641, <https://doi.org/10.1098/rspa.2015.0641>. Read in the open-access published version (PubMed Central full text, MathML of the equations), Section 2(a), the definition of $\mathbf{E}$ and equations (2.2)–(2.3) (incompressibility; second Piola–Kirchhoff stress; the methods participants used for the constraint), and Section 2(b), equations (2.4)–(2.5) (the strain energy and $Q$, with $E_{ij}$ in a local orthonormal frame with fibres along $\mathbf{e}_1$).
- J. M. Guccione, K. D. Costa and A. D. McCulloch, "Finite element stress analysis of left ventricular mechanics in the beating dog heart", *Journal of Biomechanics* 28 (1995), 1167–1177, <https://doi.org/10.1016/0021-9290(94)00174-3>, to which the source above attributes the law.
