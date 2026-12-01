# Hyperelastic material

A **hyperelastic material** is an elastic material whose stress derives from a strain-energy function of the
deformation gradient $\mathbf{F}$, with $J = \det \mathbf{F} > 0$. For an isotropic material the energy is a function
$W(I_1, I_2, I_3)$ of the isotropic [strain invariants](strain-invariants-of-a-fibre-reinforced-solid.md). With
$W_k = \partial W / \partial I_k$, its Cauchy stress is

$$\mathbf{T} = \frac{2}{J} \bigl[ (I_2 W_2 + I_3 W_3) \, \mathbf{I} + W_1 \mathbf{B} - I_3 W_2 \, \mathbf{B}^{-1} \bigr] .$$

For an incompressible material reinforced by one family of fibres with reference direction $\mathbf{M}$, the energy is
a function $\Psi(I_1, I_2, I_4, I_5)$ of the invariants, with $\psi_k = \partial \Psi / \partial I_k$, and the Cauchy stress is

$$\boldsymbol{\sigma} = -p \, \mathbf{I} + 2 \psi_1 \mathbf{B} + 2 \psi_2 \bigl( I_1 \mathbf{B} - \mathbf{B}^2 \bigr) + 2 \psi_4 \, \mathbf{m} \otimes \mathbf{m} + 2 \psi_5 \bigl( \mathbf{m} \otimes \mathbf{B} \mathbf{m} + \mathbf{B} \mathbf{m} \otimes \mathbf{m} \bigr),$$

where $\mathbf{m} = \mathbf{F} \mathbf{M}$ and $p$ is the Lagrange multiplier of the constraint $\det \mathbf{F} = 1$.

## Depends on

- [Strain invariants of a fibre-reinforced solid](strain-invariants-of-a-fibre-reinforced-solid.md), for $\mathbf{F}$, $J$, $\mathbf{B}$ and the invariants

## Proof depends on

## Sources

- R. De Pascalis, I. D. Abrahams and W. J. Parnell, "On nonlinear viscoelastic deformations: a reappraisal of Fung's quasi-linear viscoelastic model", *Proceedings of the Royal Society A* 470 (2014), 20140058, <https://doi.org/10.1098/rspa.2014.0058>. Read in the published article's JATS with MathML (PubMed Central): equations (3.13)–(3.16), the isotropic elastic stress $\mathbf{T}^{\mathrm{e}} = \beta_0 \mathbf{I} + \beta_1 \mathbf{B} + \beta_{-1} \mathbf{B}^{-1}$ with $\beta_0 = 2 J^{-1} (I_2 W_2 + I_3 W_3)$, $\beta_1 = 2 J^{-1} W_1$ and $\beta_{-1} = -2 J W_2$. Since $I_3 = J^2$, $\beta_{-1} = -2 J^{-1} I_3 W_2$, as written above.
- G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous solids", *European Journal of Mechanics A/Solids* 49 (2015), 561–569, <https://doi.org/10.1016/j.euromechsol.2014.09.005>. Read in the published article PDF, displayed as page images: Section 2.1.1, equations (21)–(22), the incompressible transversely isotropic energy and its Cauchy stress.
