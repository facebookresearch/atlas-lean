# Gasser–Ogden–Holzapfel dispersed-fibre strain energy

The Gasser–Ogden–Holzapfel model is a strain energy for an incompressible arterial layer: an isotropic neo-Hookean
groundmatrix reinforced by two families of collagen fibres with dispersed orientations. Let $\overline{\mathbf{C}}$ be the
modified right Cauchy–Green tensor and $\overline I_1 = \operatorname{tr} \overline{\mathbf{C}}$. The fibre families
$i = 1, 2$ have mean directions $\mathbf{a}_{0i}$ and a common dispersion parameter $\kappa \in [0, \tfrac{1}{3}]$, with
[generalized structure tensors](generalized-structure-tensor-of-a-dispersed-fibre-family.md)

$$\mathbf{H}_i = \kappa \mathbf{I} + (1 - 3\kappa) \, \mathbf{a}_{0i} \otimes \mathbf{a}_{0i} .$$

The isochoric strain energy is

$$\overline\Psi = \tfrac{1}{2} c \bigl( \overline I_1 - 3 \bigr) + \sum_{i=1,2} \frac{k_1}{2 k_2} \Bigl[ \exp\bigl( k_2 \overline E_i^2 \bigr) - 1 \Bigr], \qquad \overline E_i = \mathbf{H}_i : \overline{\mathbf{C}} - 1 .$$

Here $c$ is the neo-Hookean parameter, $k_1 > 0$ is a stress-like and $k_2 > 0$ a dimensionless parameter, and
$\overline E_i$ is a strain-like quantity for the mean direction of family $i$. Writing
$\overline I_{4i} = \mathbf{a}_{0i} \cdot \overline{\mathbf{C}} \mathbf{a}_{0i}$, it equals
$\overline E_i = \kappa \overline I_1 + (1 - 3\kappa) \overline I_{4i} - 1$. Fibres do not support compression: the anisotropic part $(1 - 3\kappa) \, \mathbf{a}_{0i} \otimes \mathbf{a}_{0i}$
contributes to $\mathbf{H}_i$ only when $\overline{\mathbf{C}} : (\mathbf{a}_{0i} \otimes \mathbf{a}_{0i}) > 1$.

## Remarks

These remarks are background from the source; they are not part of the definition.

- For $\kappa = 0$ the energy reduces to the model without dispersion.

## Depends on

- [Generalized structure tensor of a dispersed fibre family](generalized-structure-tensor-of-a-dispersed-fibre-family.md), for $\mathbf{H}_i$ and $\kappa$
- [Strain invariants of a fibre-reinforced solid](strain-invariants-of-a-fibre-reinforced-solid.md), for $\overline{\mathbf{C}}$, $\overline I_1$ and $\overline I_{4i}$

## Proof depends on

## Sources

- T. C. Gasser, R. W. Ogden and G. A. Holzapfel, "Hyperelastic modelling of arterial layers with distributed collagen fibre orientations", *Journal of the Royal Society Interface* 3 (2006), 15–35, <https://doi.org/10.1098/rsif.2005.0073>, Sections 4.1–4.2, pp. 25–26, equations (4.5)–(4.7):
    - the split into groundmatrix and fibre potentials;
    - the neo-Hookean groundmatrix and the fibre potential;
    - $\overline E_i$ and the parameters;
    - the compression assumption on the anisotropic part of $\mathbf{H}_i$;
    - Remark 4.3, the form in $\overline I_1$ and $\overline I_{4i}$ and the reduction at $\kappa = 0$;
    - Section 4.1, p. 25: $\kappa \in [0, 1/3]$.

    The convexity properties the source discusses for this assumption are not stated here.
