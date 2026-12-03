# Curie's symmetry principle

If an effect depends equivariantly on its cause, every symmetry of the cause is a symmetry of the effect. With the symmetry groups of a polar vector and an axial vector under $O(3)$, this forbids an isotropic medium from polarizing in a magnetic field alone, or magnetizing in an electric field alone.

Let a group $G$ act on sets $X$ (causes) and $Y$ (effects), and let $\Phi \colon X \to Y$ be equivariant: $\Phi(g \cdot x) = g \cdot \Phi(x)$ for all $g \in G$ and $x \in X$. Write $G_x = \{g \in G : g \cdot x = x\}$ for the stabilizer.

In parts 2 to 5, $O(3)$ acts on polar vectors by $g \cdot E = gE$ and on axial vectors by $g \cdot B = (\det g)\, gB$.

1. $G_x \le G_{\Phi(x)}$ for every $x \in X$. Equivalently, if $g \cdot \Phi(x) \neq \Phi(x)$ then $g \cdot x \neq x$: an asymmetry of the effect is present in the cause. The inclusion can be strict.
2. For $E \neq 0$, the stabilizer of the polar vector $E$ is $\{g \in O(3) : gE = E\}$: the rotations about the axis of $E$ and the reflections in planes containing it, a group isomorphic to $O(2)$ that contains neither $-I$ nor the reflection in the plane perpendicular to $E$ (Curie's symmetry of a truncated cone).
3. For $B \neq 0$, the stabilizer of the axial vector $B$ is $\{\pm R : R \in SO(3),\ RB = B\}$: the rotations about the axis of $B$ together with their products with the inversion $-I$, among them the reflection in the plane perpendicular to $B$; it is isomorphic to $SO(2) \times \mathbb{Z}/2$ and contains no reflection in a plane containing $B$ (Curie's symmetry of a rotating cylinder).
4. If a response $P \colon \mathbb{R}^3 \to \mathbb{R}^3$ from axial vectors to polar vectors is $O(3)$-equivariant, $P\big((\det g)\, gB\big) = g P(B)$, then $P = 0$. If a response $M$ from polar vectors to axial vectors is $O(3)$-equivariant, $M(gE) = (\det g)\, g M(E)$, then $M = 0$.
5. If a point group $G \le O(3)$ contains $-I$, the only polar vector fixed by $G$ is $0$, while every axial vector is fixed by $-I$.

Part 4 is about an isotropic medium, whose symmetry group is all of $O(3)$; a crystal has a smaller group and part 1 then allows such cross responses for suitable groups. Part 5 is the symmetry reason why a centrosymmetric crystal cannot carry a spontaneous electric polarization.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1: if $g \cdot x = x$ then $g \cdot \Phi(x) = \Phi(g \cdot x) = \Phi(x)$; for strictness take $\Phi$ constant. Part 2: $g$ fixes the unit vector $e = E/|E|$, so it preserves $e^\perp$ and acts there as an element of $O(2)$. Part 3: $(\det g)\, gB = B$ means $gB = B$ with $\det g = 1$, or $gB = -B$ with $\det g = -1$, that is $g = -R$ with $R \in SO(3)$ and $RB = B$. Part 4: with $g = -I$, $(\det g)\, gB = B$, so $P(B) = -P(B)$; for $M$, a reflection $\sigma$ in a plane containing $E$ gives $M(E) = -\sigma M(E)$, so $M(E)$ is normal to every plane containing $E$, hence $0$. Part 5: $-I \cdot E = -E$ for polar and $+B$ for axial vectors.

## Sources

- P. Curie, "Sur la symétrie dans les phénomènes physiques, symétrie d'un champ électrique et d'un champ magnétique", *Journal de Physique Théorique et Appliquée* 3 (1894), 393–415: Section I for the principle, Section IV for the groups with an axis of isotropy and the symmetries of the electric and magnetic fields. [doi:10.1051/jphystap:018940030039300](https://doi.org/10.1051/jphystap:018940030039300)
- *Œuvres de Pierre Curie*, Société française de physique, Gauthier-Villars, Paris, 1908, pp. 118–141 (reprint of the same paper). [archive.org](https://archive.org/details/oeuvresdepierrec00curi)
