# Strain invariants of a fibre-reinforced solid

Let a body deform with deformation gradient $\mathbf{F}$, with $J = \det \mathbf{F} > 0$. Its right and left
Cauchy–Green tensors are $\mathbf{C} = \mathbf{F}^{\mathrm{T}} \mathbf{F}$ and $\mathbf{B} = \mathbf{F} \mathbf{F}^{\mathrm{T}}$.

The **isotropic invariants** are

$$I_1 = \operatorname{tr} \mathbf{C}, \qquad I_2 = \tfrac{1}{2} \bigl[ I_1^2 - \operatorname{tr}(\mathbf{C}^2) \bigr], \qquad I_3 = \det \mathbf{C} = J^2 ;$$

they take the same values when computed from $\mathbf{B}$.

Suppose the material is reinforced by a family of parallel fibres whose direction in the reference configuration is
the unit vector $\mathbf{M}$. The **anisotropic invariants** of that family are

$$I_4 = \mathbf{M} \cdot \mathbf{C} \mathbf{M}, \qquad I_5 = \mathbf{M} \cdot \mathbf{C}^2 \mathbf{M}.$$

$I_4$ is the square of the stretch of a fibre, whose current direction is $\mathbf{m} = \mathbf{F} \mathbf{M}$. A second
family with reference direction $\mathbf{M}'$ has the corresponding invariant $I_6 = \mathbf{M}' \cdot \mathbf{C} \mathbf{M}'$.

The **distortional (isochoric) part** of the deformation is $\overline{\mathbf{F}} = J^{-1/3} \mathbf{F}$, so that
$\det \overline{\mathbf{F}} = 1$. Its right Cauchy–Green tensor is $\overline{\mathbf{C}} = J^{-2/3} \mathbf{C}$, and

$$\overline I_1 = J^{-2/3} I_1, \qquad \overline I_4 = J^{-2/3} I_4, \qquad \overline I_6 = J^{-2/3} I_6 .$$

It follows from $\overline{\mathbf{C}} = J^{-2/3} \mathbf{C}$ that the corresponding $\overline I_2 = J^{-4/3} I_2$ and
$\overline I_5 = J^{-4/3} I_5$. In the undeformed configuration, $\mathbf{F} = \mathbf{C} = \mathbf{I}$, so $I_1 = I_2 = 3$ and
$I_3 = I_4 = I_5 = 1$.

## Depends on

## Proof depends on

## Sources

- G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous solids", *European Journal of Mechanics A/Solids* 49 (2015), 561–569, <https://doi.org/10.1016/j.euromechsol.2014.09.005>. Read in the published article PDF, displayed as page images (journal pages 562–563):
    - equation (21), which defines $I_1, I_2, I_4, I_5$ for a preferred direction;
    - equations (9)–(10), which give the fibre invariants $I_{4i}$ of two families ($I_4$ and $I_6$ here) and the isochoric forms $\overline{\mathbf{C}} = J^{-2/3} \mathbf{C}$, $\overline I_1 = J^{-2/3} I_1$, $\overline I_{4i} = J^{-2/3} I_{4i}$.
- R. De Pascalis, I. D. Abrahams and W. J. Parnell, "On nonlinear viscoelastic deformations: a reappraisal of Fung's quasi-linear viscoelastic model", *Proceedings of the Royal Society A* 470 (2014), 20140058, <https://doi.org/10.1098/rspa.2014.0058>. Read in the published article's JATS with MathML (PubMed Central): equation (3.2), $I_1, I_2, I_3$ in terms of $\mathbf{B}$, with $I_3 = \det \mathbf{B} = J^2$.

The scalings of $\overline I_2$ and $\overline I_5$ and the reference values are derived here from the definitions; the sources above do not print them in this form.
