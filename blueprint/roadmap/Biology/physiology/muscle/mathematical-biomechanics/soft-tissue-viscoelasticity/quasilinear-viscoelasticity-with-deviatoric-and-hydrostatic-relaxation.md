# Quasilinear viscoelasticity with deviatoric and hydrostatic relaxation

Fung's quasilinear viscoelastic (QLV) law makes the stress a linear functional of the history of an instantaneous
nonlinear elastic stress. It uses a reduced relaxation function that does not depend on the strain. In the isotropic
form used here, the body is undeformed before time $0$: $\mathbf{F}(s) = \mathbf{I}$ for $s < 0$. For $0 \le s \le t$,
$\mathbf{F}(s) = \partial \mathbf{x}(s) / \partial \mathbf{X}$, with $J = \det \mathbf{F} > 0$. This page restricts to deformation
histories $s \mapsto \mathbf{F}(s)$ that are continuously differentiable on $\mathbb{R}$, with $\mathbf{F}(0) = \mathbf{I}$, so there is no
jump at time $0$. The jump case, which needs a Stieltjes reading of the integrals, is not stated.

Let $W(I_1, I_2, I_3)$ be a twice continuously differentiable isotropic
[hyperelastic](../fibre-reinforced-hyperelasticity/hyperelastic-material.md) strain energy with instantaneous elastic Cauchy stress $\mathbf{T}^{\mathrm{e}}$. Split that stress into its
deviatoric and hydrostatic parts,

$$\mathbf{T}^{\mathrm{e}}_{\mathrm{H}} = \tfrac{1}{3} \operatorname{tr}\bigl( \mathbf{T}^{\mathrm{e}} \bigr) \mathbf{I}, \qquad \mathbf{T}^{\mathrm{e}}_{\mathrm{D}} = \mathbf{T}^{\mathrm{e}} - \mathbf{T}^{\mathrm{e}}_{\mathrm{H}},$$

and pull each back to a second Piola–Kirchhoff stress:

$$\boldsymbol{\Pi}^{\mathrm{e}}_{\mathrm{D}} = J \mathbf{F}^{-1} \mathbf{T}^{\mathrm{e}}_{\mathrm{D}} \mathbf{F}^{-\mathrm{T}}, \qquad \boldsymbol{\Pi}^{\mathrm{e}}_{\mathrm{H}} = J \mathbf{F}^{-1} \mathbf{T}^{\mathrm{e}}_{\mathrm{H}} \mathbf{F}^{-\mathrm{T}} .$$

The subscripts name the Cauchy components that are pulled back. They are not the deviatoric and hydrostatic parts of the
second Piola–Kirchhoff stress.

With two continuous scalar reduced relaxation functions $\mathcal{D}$ and $\mathcal{H}$ on $[0, \infty)$, normalized by
$\mathcal{D}(0) = \mathcal{H}(0) = 1$, the viscoelastic second Piola–Kirchhoff stress is

$$\boldsymbol{\Pi}(t) = \int_{-\infty}^{t} \mathcal{D}(t - s) \, \frac{\partial}{\partial s} \boldsymbol{\Pi}^{\mathrm{e}}_{\mathrm{D}}(s) \, ds + \int_{-\infty}^{t} \mathcal{H}(t - s) \, \frac{\partial}{\partial s} \boldsymbol{\Pi}^{\mathrm{e}}_{\mathrm{H}}(s) \, ds .$$

The Cauchy stress is $\mathbf{T}(t) = J^{-1} \mathbf{F}(t) \, \boldsymbol{\Pi}(t) \, \mathbf{F}^{\mathrm{T}}(t)$. The law is objective. The two
relaxation functions model distinct relaxation of the shear and volumetric responses. In general the first term of the
resulting Cauchy stress is not deviatoric and the second is not purely hydrostatic. The reference configuration is
assumed stress free: $W_1 + 2 W_2 + W_3 = 0$ at $(I_1, I_2, I_3) = (3, 3, 1)$. Under this assumption both
$\mathbf{T}^{\mathrm{e}}_{\mathrm{D}}$ and $\mathbf{T}^{\mathrm{e}}_{\mathrm{H}}$ vanish in the undeformed state.

## Depends on

- [Hyperelastic material](../fibre-reinforced-hyperelasticity/hyperelastic-material.md), for the strain energy and its elastic stress
- [Strain invariants of a fibre-reinforced solid](../fibre-reinforced-hyperelasticity/strain-invariants-of-a-fibre-reinforced-solid.md), for $\mathbf{F}$, $J$ and the isotropic invariants

## Proof depends on

## Sources

- R. De Pascalis, I. D. Abrahams and W. J. Parnell, "On nonlinear viscoelastic deformations: a reappraisal of Fung's quasi-linear viscoelastic model", *Proceedings of the Royal Society A* 470 (2014), 20140058, <https://doi.org/10.1098/rspa.2014.0058>. Read in the published article's JATS with MathML (PubMed Central), Section 3: the deformation history (3.1), the invariants (3.2), the split of the elastic stress (3.5)–(3.6), its pull-back (3.7)–(3.9), the relaxation law (3.10)–(3.11) with $\mathcal{D}(0) = \mathcal{H}(0) = 1$, the remark on objectivity that precedes (3.21), and the reference condition (3.21), $W_1 + 2 W_2 + W_3 = 0$.
- Y. C. Fung, *Biomechanics: Mechanical Properties of Living Tissues*, Springer-Verlag, New York, 1981, the origin of the quasilinear viscoelastic hypothesis, cited by the source above.
