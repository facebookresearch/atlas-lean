# Generalized Hill model of active contraction

The **generalized Hill model** combines the multiplicative kinematics of active strain with an additive split of the
energy. It is a continuum version of a Hill element: a passive branch in parallel with an active branch, the active
branch being a contractile element in series with an elastic one.

**One-dimensional form.** The stretch $\lambda > 0$ splits as $\lambda = \lambda_e \lambda_a$, with an active stretch $\lambda_a > 0$
driven by the excitation, and $\lambda_a < 1$ under contraction. The energies $\hat\psi_p$ and $\tilde\psi_a$ are differentiable
on $(0, \infty)$. The free energy is

$$\psi = \hat\psi_p(\lambda) + \hat\psi_a(\lambda, \lambda_a), \qquad \hat\psi_a(\lambda, \lambda_a) = \tilde\psi_a(\lambda_e), \quad \lambda_e = \lambda / \lambda_a,$$

and the nominal stress splits accordingly as $P = \hat P_p(\lambda) + \hat P_a(\lambda, \lambda_a)$, where

$$\hat P_p(\lambda) = \partial_\lambda \hat\psi_p(\lambda), \qquad \hat P_a(\lambda, \lambda_a) = \partial_{\lambda_e} \tilde\psi_a(\lambda_e) / \lambda_a .$$

**Three-dimensional form.** The deformation gradient splits as $\mathbf{F} = \mathbf{F}_e \mathbf{F}_a$, where
neither factor need be a gradient. For an orthotropic contractile material with orthonormal material directions $\mathbf{m}$, $\mathbf{n}$,
$\mathbf{k}$ and structural tensors $\mathbf{A}_m = \mathbf{m} \otimes \mathbf{m}$, $\mathbf{A}_n = \mathbf{n} \otimes \mathbf{n}$, $\mathbf{A}_k = \mathbf{k} \otimes \mathbf{k}$,

$$\mathbf{F}_a = \mathbf{1} + (\lambda_{ma} - 1) \mathbf{A}_m + (\lambda_{na} - 1) \mathbf{A}_n + (\lambda_{ka} - 1) \mathbf{A}_k,$$

with positive active stretches $\lambda_{\alpha a} = \hat\lambda_{\alpha a}(\Phi) > 0$ given functions of the transmembrane
potential $\Phi$, so that $\mathbf{F}_a$ is invertible. The energies $\Psi_p$ and $\hat\Psi_a$ are differentiable in $\mathbf{g}$. The free energy is the sum of a passive part of the total deformation and an active part of its elastic part,

$$\Psi = \Psi_p(\mathbf{g}; \mathbf{F}) + \hat\Psi_a(\mathbf{g}; \mathbf{F}_e), \qquad \mathbf{F}_e = \mathbf{F} \mathbf{F}_a^{-1},$$

where $\mathbf{g}$ is the current metric. The Kirchhoff stress is given by the Doyle–Ericksen formula
$\boldsymbol{\tau} = 2 \, \partial_{\mathbf{g}} \Psi$, so it splits as
$\boldsymbol{\tau} = \hat{\boldsymbol{\tau}}_p(\mathbf{g}; \mathbf{F}) + \hat{\boldsymbol{\tau}}_a(\mathbf{g}; \mathbf{F}_e)$.

The model thus differs from the pure active strain approach, in which the whole
energy is a function of $\mathbf{F}_e$. It also differs from an active stress added to a passive law.

## Depends on

- [Hyperelastic material](../fibre-reinforced-hyperelasticity/hyperelastic-material.md), for stress derived from a free energy

## Proof depends on

## Sources

- S. Göktepe, A. Menzel and E. Kuhl, "The generalized Hill model: a kinematic approach towards active muscle contraction", *Journal of the Mechanics and Physics of Solids* 72 (2014), 20–39, <https://doi.org/10.1016/j.jmps.2014.07.015>. Read in the author manuscript of that article in PubMed Central (PMC4159623, MathML of the equations):
    - Section 2, equations (1)–(4): the one-dimensional split and the stresses;
    - Section 3.1, equations (11)–(13): the decomposition and the orthotropic active part;
    - Section 3.3, equations (19)–(20): the additive energy, the Doyle–Ericksen formula and $\mathbf{F}_e = \mathbf{F} \mathbf{F}_a^{-1}$.

    The source contrasts its additive split with formulations in which the whole energy depends on the elastic part. Its electrophysiological coupling (Aliev–Panfilov excitation, equations (5) and (16)–(22)) and its finite element formulation are not stated here.
