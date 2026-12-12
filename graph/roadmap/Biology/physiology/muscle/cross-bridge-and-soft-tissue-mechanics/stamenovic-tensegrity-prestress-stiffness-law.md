# Stamenovic-Ingber tensegrity prestress-stiffness proportionality

In a tensegrity model of the cytoskeleton, deformations along infinitesimal mechanisms stretch no member to first order, so their stiffness is purely geometric and proportional to prestress, $G=cP$, explaining the linear stiffening of cells with contractile tension.

Let a pin-jointed tensegrity of cables and struts be in self-equilibrium with member forces $Ps_e$, where $s$ is a fixed self-stress state and $P>0$ the prestress, so that its tangent stiffness is $K=K_M+PK_G^{(1)}$ with $K_M$ the material stiffness and $K_G^{(1)}$ the geometric stiffness of $s$. Let $\mathcal M$ be the space of infinitesimal mechanisms (nodal displacements producing no first-order member length change), and let $G$ be the shear modulus for an imposed shear realized by displacements in $\mathcal M$.

**Theorem (Stamenovic, Fredberg, Wang, Butler and Ingber, 1996).** Under the hypotheses above $K_M\mathbf d=0$ for $\mathbf d\in\mathcal M$, so the second-order energy of such deformations is purely geometric and

$$
G=c\,P,
$$

with $c$ depending only on the geometry and $s$; in particular $G\to0$ as $P\to0$. In the inextensible-member limit of the source's cytoskeleton model, the shear deformation lies in $\mathcal M$ and this proportionality gives the network shear modulus.

## Depends on

None.

## Proof depends on

- [Unique displacement of a determinate system with nonzero weights](../../../../Physics/elasticity-and-structures/pin-jointed-trusses/reduced-stiffness-exists-unique.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pin-jointed tensegrity in self-equilibrium and its tangent stiffness as the sum of a material part and a geometric part linear in member forces
2. Infinitesimal mechanisms: deformations producing no first-order member length change, on which the material part vanishes
3. Shear stiffness along mechanism deformations proportional to prestress, and the inextensible-member limit used for the cytoskeleton model

## Sources

- [D. Stamenovic, J. J. Fredberg, N. Wang, J. P. Butler and D. E. Ingber, *A microstructural approach to cytoskeletal mechanics based on tensegrity*, J. Theor. Biol. 181 (1996), 125-136](https://doi.org/10.1006/jtbi.1996.0120)
