# Weak generation and infinitesimal generation

Let $s:\mathcal E\to\mathcal L$ be a connected geometric morphism of elementary toposes.
It **weakly generates** $\mathcal E$ if, for every Lawvere–Tierney topology $j$ on
$\mathcal E$,

$$
\bigl(\text{every }s^*Y,\ Y\in\mathcal L,\text{ is a }j\text{-sheaf}\bigr)
\quad\Longrightarrow\quad j=1_\Omega.
$$

Equivalently, the strongest local operator for which all $s^*Y$ are sheaves is the
identity operator. A Lawvere–Tierney topology is an endomorphism $j:\Omega\to\Omega$
with $j(\top)=\top$, $j^2=j$ and $j(P\wedge Q)=j(P)\wedge j(Q)$.
A $j$-sheaf has unique extensions of morphisms into it across every $j$-dense
monomorphism; density of $A\rightarrowtail B$ means $j\circ\chi_A=\top_B$.

For a topos of cohesion $p:\mathcal E\to\mathcal S$, its **substance subcategory** is the
full subcategory of objects $X$ on which the canonical points-to-pieces map
$\theta_X:p_*X\to p_!X$ is invertible. When this inclusion is the inverse image $s^*$ of a
connected geometric morphism, that morphism is its substance quotient. Calling the topos
**infinitesimally generated** means that its substance quotient weakly generates it.
The weak-generation definition itself applies to any connected $s$, not only to a
substance quotient. It is not a claim that the substance quotient exists under no
completeness assumptions.

## Depends on

- [Connected geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/connected-geometric-morphism.md)
- [Elementary topos](../../elementary-toposes/is-topos.md)
- [Category of cohesion](../categories-of-cohesion/category-of-cohesion.md)
- [Canonical points-to-pieces transformation](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/points-to-pieces-transformation.md)

## Proof depends on

## Sources

- F. W. Lawvere, *Axiomatic cohesion*, Theory and Applications of Categories 19 (2007),
  41–49, Definition 6 and Proposition 6; Theorem 2 identifies the substance subcategory
  under its completeness conditions.
  [Paper](https://tac.mta.ca/tac/volumes/19/3/19-03.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §V.1,
  definition of a Lawvere–Tierney topology, and §V.2, definition of a $j$-sheaf.
