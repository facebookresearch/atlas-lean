# Quasilinear viscoelasticity with deviatoric and hydrostatic relaxation

Fung's quasilinear viscoelastic (QLV) law makes the stress a linear functional of the history of an instantaneous
nonlinear elastic stress. It uses a reduced relaxation function that does not depend on the strain. In the isotropic
form used here, the body is undeformed before time $0$: $\mathbf{F}(s) = \mathbf{I}$ for $s < 0$. For $0 \le s \le t$,
$\mathbf{F}(s) = \partial \mathbf{x}(s) / \partial \mathbf{X}$, with $J = \det \mathbf{F} > 0$. On this page the deformation history
$s \mapsto \mathbf{F}(s)$ is continuously differentiable on $\mathbb{R}$, with $\mathbf{F}(0) = \mathbf{I}$; histories with a jump at time $0$
are not covered.

Let $W(I_1, I_2, I_3)$ be an isotropic
[hyperelastic](../fibre-reinforced-hyperelasticity/hyperelastic-material.md) strain energy, on this page twice continuously differentiable, with instantaneous elastic Cauchy stress $\mathbf{T}^{\mathrm{e}}$. Assume a
stress-free reference configuration, which the source expresses as $W_1 + 2 W_2 + W_3 = 0$ at $(I_1, I_2, I_3) = (3, 3, 1)$,
with $W_k = \partial W / \partial I_k$. Split $\mathbf{T}^{\mathrm{e}}$ into its
deviatoric and hydrostatic parts,

$$\mathbf{T}^{\mathrm{e}}_{\mathrm{H}} = \tfrac{1}{3} \operatorname{tr}\bigl( \mathbf{T}^{\mathrm{e}} \bigr) \mathbf{I}, \qquad \mathbf{T}^{\mathrm{e}}_{\mathrm{D}} = \mathbf{T}^{\mathrm{e}} - \mathbf{T}^{\mathrm{e}}_{\mathrm{H}},$$

and pull each back to a second Piola–Kirchhoff stress:

$$\boldsymbol{\Pi}^{\mathrm{e}}_{\mathrm{D}} = J \mathbf{F}^{-1} \mathbf{T}^{\mathrm{e}}_{\mathrm{D}} \mathbf{F}^{-\mathrm{T}}, \qquad \boldsymbol{\Pi}^{\mathrm{e}}_{\mathrm{H}} = J \mathbf{F}^{-1} \mathbf{T}^{\mathrm{e}}_{\mathrm{H}} \mathbf{F}^{-\mathrm{T}} .$$

The subscripts name the Cauchy components that are pulled back. They are not the deviatoric and hydrostatic parts of the
second Piola–Kirchhoff stress.

With two scalar reduced relaxation functions $\mathcal{D}$ and $\mathcal{H}$, continuous on $[0, \infty)$ and normalized by
$\mathcal{D}(0) = \mathcal{H}(0) = 1$, the viscoelastic second Piola–Kirchhoff stress is

$$\boldsymbol{\Pi}(t) = \int_{-\infty}^{t} \mathcal{D}(t - s) \, \frac{\partial}{\partial s} \boldsymbol{\Pi}^{\mathrm{e}}_{\mathrm{D}}(s) \, ds + \int_{-\infty}^{t} \mathcal{H}(t - s) \, \frac{\partial}{\partial s} \boldsymbol{\Pi}^{\mathrm{e}}_{\mathrm{H}}(s) \, ds .$$

The Cauchy stress is $\mathbf{T}(t) = J^{-1} \mathbf{F}(t) \, \boldsymbol{\Pi}(t) \, \mathbf{F}^{\mathrm{T}}(t)$.

## Remarks

These remarks are background from the source; they are not part of the definition.

- The law is objective.
- The two relaxation functions model distinct relaxation of the shear and volumetric responses.
- In general, the first term of the resulting Cauchy stress is not deviatoric, and so the second is not purely hydrostatic.
- When there is no deformation, $\mathbf{B} = \mathbf{I}$, $\mathbf{T}^{\mathrm{e}}_{\mathrm{D}}$ vanishes, and $\mathbf{T}^{\mathrm{e}}_{\mathrm{H}}$ vanishes because of the stress-free assumption on $W$.

## Depends on

- [Hyperelastic material](../fibre-reinforced-hyperelasticity/hyperelastic-material.md), for $\mathbf{B}$, the invariants, the strain energy and its elastic stress
- [Deviatoric stress](../../../../../Physics/elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/deviatoric-stress.md), for the split of the instantaneous elastic Cauchy stress

## Proof depends on

## Sources

- R. De Pascalis, I. D. Abrahams and W. J. Parnell, "On nonlinear viscoelastic deformations: a reappraisal of Fung's quasi-linear viscoelastic model", *Proceedings of the Royal Society A* 470 (2014), 20140058, <https://doi.org/10.1098/rspa.2014.0058>, cited from the open-access published version (PubMed Central, PMC4042724), Section 3: the deformation history (3.1); the invariants (3.2); the split of the elastic stress (3.5)–(3.6) and its pull-back (3.7)–(3.9), with the remark that the subscripts do not denote the deviatoric and hydrostatic parts of the second Piola–Kirchhoff stress; the relaxation law (3.10)–(3.11) with $\mathcal{D}(0) = \mathcal{H}(0) = 1$ and the shear and compressional roles of $\mathcal{D}$ and $\mathcal{H}$; and, before (3.21), objectivity, the non-deviatoric first term, the vanishing of both elastic parts without deformation, and the relation (3.21).

    The regularity conditions are this page's. The relation $W_1 + 2W_2 + W_3 = 0$ at $(3, 3, 1)$ is the source's (3.21), a condition the source says the strain energy "has always to satisfy".
- Y. C. Fung, *Biomechanics: Mechanical Properties of Living Tissues*, Springer-Verlag, New York, 1981, the origin of the quasilinear viscoelastic hypothesis, cited by the source above.
