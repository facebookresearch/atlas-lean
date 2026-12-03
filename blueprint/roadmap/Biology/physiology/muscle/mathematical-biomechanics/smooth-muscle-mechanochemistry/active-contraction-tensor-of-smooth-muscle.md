# Active contraction tensor of smooth muscle

In the mechanochemical continuum model of Stålhand, Klarbring and Holzapfel, the deformation gradient of smooth-muscle
tissue is split multiplicatively as $\mathbf{F} = \mathbf{F}_e \mathbf{F}_a$, into an elastic part $\mathbf{F}_e$ and an
active part $\mathbf{F}_a$. Let $\{\boldsymbol{\Pi}_1, \boldsymbol{\Pi}_2, \boldsymbol{\Pi}_3\}$ be fibre vectors in the
reference tangent space:

- $\boldsymbol{\Pi}_1$ and $\boldsymbol{\Pi}_2$ are parallel to the two collagen fibre families;
- $\boldsymbol{\Pi}_3$ is not in their plane.

Let $\{\boldsymbol{\Pi}^1, \boldsymbol{\Pi}^2, \boldsymbol{\Pi}^3\}$ be the dual basis, with
$\boldsymbol{\Pi}^i \cdot \boldsymbol{\Pi}_j = \delta^i_j$. The cells contract along the fibre vectors without changing
their directions, with the same contraction stretch $\lambda_a > 0$ along $\boldsymbol{\Pi}_1$ and $\boldsymbol{\Pi}_2$. The
active part is

$$\mathbf{F}_a = \lambda_1 \boldsymbol{\Pi}_1 \otimes \boldsymbol{\Pi}^1 + \lambda_2 \boldsymbol{\Pi}_2 \otimes \boldsymbol{\Pi}^2 + \lambda_3 \boldsymbol{\Pi}_3 \otimes \boldsymbol{\Pi}^3, \qquad \lambda_1 = \lambda_2 = \lambda_a .$$

The tissue is incompressible, $\det \mathbf{F} = \det \mathbf{F}_e = 1$, and the active part also satisfies
$\det \mathbf{F}_a = 1$, with $\lambda_3 = \lambda_a^{-2}$, so that

$$\mathbf{F}_a = \lambda_a \boldsymbol{\Pi}_1 \otimes \boldsymbol{\Pi}^1 + \lambda_a \boldsymbol{\Pi}_2 \otimes \boldsymbol{\Pi}^2 + \lambda_a^{-2} \boldsymbol{\Pi}_3 \otimes \boldsymbol{\Pi}^3 .$$

## Remarks

These remarks are background from the source; they are not part of the definition.

- The determinant of the active part is

    $$\det \mathbf{F}_a = \frac{(\mathbf{F}_a \boldsymbol{\Pi}_1 \times \mathbf{F}_a \boldsymbol{\Pi}_2) \cdot \mathbf{F}_a \boldsymbol{\Pi}_3}{(\boldsymbol{\Pi}_1 \times \boldsymbol{\Pi}_2) \cdot \boldsymbol{\Pi}_3} = \lambda_1 \lambda_2 \lambda_3 ,$$

    which gives $\lambda_3 = \lambda_a^{-2}$ under $\det \mathbf{F}_a = 1$.

- Its rate is $\dot{\mathbf{F}}_a = \dfrac{\partial \mathbf{F}_a}{\partial \lambda_a} \dot\lambda_a$, with

    $$\frac{\partial \mathbf{F}_a}{\partial \lambda_a} = \boldsymbol{\Pi}_1 \otimes \boldsymbol{\Pi}^1 + \boldsymbol{\Pi}_2 \otimes \boldsymbol{\Pi}^2 - 2 \lambda_a^{-3} \boldsymbol{\Pi}_3 \otimes \boldsymbol{\Pi}^3 .$$

## Depends on

## Proof depends on

## Sources

- J. Stålhand, A. Klarbring and G. A. Holzapfel, "A mechanochemical 3D continuum model for smooth muscle contraction under finite strains", *Journal of Theoretical Biology* 268 (2011), 120–130, <https://doi.org/10.1016/j.jtbi.2010.10.008>, cited from the authors' accepted manuscript (HAL, hal-00642436), whose numbering and pages are used here: Section 2.2, pp. 9–11, the decomposition (3) and equations (4)–(9).

    The condition $\lambda_a > 0$ is this page's.

    The model's balance laws, its dissipation inequality and the evolution laws derived from it are not stated here. Nor are its free-energy functions, which couple to the Hai–Murphy kinetics.
