# Strain invariants of a fibre-reinforced solid

Let a body deform with deformation gradient $\mathbf{F}$, with $J = \det \mathbf{F} > 0$. Its right Cauchy–Green tensor is
$\mathbf{C} = \mathbf{F}^{\mathrm{T}} \mathbf{F}$ and its left Cauchy–Green tensor is $\mathbf{B} = \mathbf{F} \mathbf{F}^{\mathrm{T}}$.

Suppose the material has a preferred (fibre) direction, the unit vector $\mathbf{M}$ in the reference configuration. The
**invariants** of $\mathbf{C}$ for that direction are

$$I_1 = \operatorname{tr} \mathbf{C}, \qquad I_2 = \tfrac{1}{2} \bigl[ I_1^2 - \operatorname{tr}(\mathbf{C}^2) \bigr], \qquad I_4 = \mathbf{M} \cdot (\mathbf{C} \mathbf{M}), \qquad I_5 = \mathbf{M} \cdot (\mathbf{C}^2 \mathbf{M}) .$$

For two fibre families with reference mean directions $\mathbf{a}_{01}$ and $\mathbf{a}_{02}$, the
corresponding invariants are $I_{4i} = \mathbf{C} : (\mathbf{a}_{0i} \otimes \mathbf{a}_{0i})$, $i = 1, 2$.

The **isochoric (distortional) part** of the deformation is $\overline{\mathbf{F}} = J^{-1/3} \mathbf{F}$, with
$\det \overline{\mathbf{F}} = 1$. The modified tensor and invariants are

$$\overline{\mathbf{C}} = J^{-2/3} \mathbf{C}, \qquad \overline I_1 = J^{-2/3} I_1, \qquad \overline I_{4i} = J^{-2/3} I_{4i} .$$

## Remarks

These remarks are background from the source; they are not part of the definition.

- With $\mathbf{m} = \mathbf{F} \mathbf{M}$, the invariant $I_4 = \mathbf{m} \cdot \mathbf{m}$ is the square of the stretch in the direction $\mathbf{M}$.

## Depends on

## Proof depends on

## Sources

- G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous solids", *European Journal of Mechanics A/Solids* 49 (2015), 561–569, <https://doi.org/10.1016/j.euromechsol.2014.09.005>:
    - p. 562: $\mathbf{C} = \mathbf{F}^{\mathrm{T}} \mathbf{F}$, the fibre invariants (9), the split $\mathbf{F} = J^{1/3} \overline{\mathbf{F}}$ with $J = \det \mathbf{F}$ and $\det \overline{\mathbf{F}} = 1$, and the isochoric forms (10);
    - p. 563: the square of the stretch in a direction $\mathbf{N}$, $\mathbf{n} \cdot \mathbf{n} = \mathbf{N} \cdot (\mathbf{C} \mathbf{N})$ with $\mathbf{n} = \mathbf{F} \mathbf{N}$; the invariants (21); and $\mathbf{b} = \mathbf{F} \mathbf{F}^{\mathrm{T}}$ after (22).
