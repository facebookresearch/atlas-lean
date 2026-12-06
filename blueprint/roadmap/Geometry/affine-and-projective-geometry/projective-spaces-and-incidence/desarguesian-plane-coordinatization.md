# Coordinatization of Desarguesian projective planes

Every Desarguesian synthetic projective plane is isomorphic to the projective plane $\mathbb{P}(D^3)$ of a three-dimensional left vector space over a division ring $D$, with $D$ determined up to isomorphism.

Let $\Pi = (\mathcal{P}, \mathcal{L}, I)$ be a Desarguesian synthetic projective plane. Then there exists a division ring $D$ such that $\Pi$ is isomorphic as an incidence structure to $\mathbb{P}(D^3)$. Moreover, if $\mathbb{P}(D_1^3) \cong \mathbb{P}(D_2^3)$ for two division rings $D_1, D_2$, then $D_1$ and $D_2$ are isomorphic as rings.

More generally, every Veblen–Young projective space of projective dimension at least $3$ is isomorphic to $\mathbb{P}(V)$ for a left vector space $V$ over a division ring $D$.

## Depends on

- [Projective space of a vector space over a division ring](projective-space-of-a-vector-space.md)
- [Desargues's theorem](desargues-configuration-and-theorem.md)

## Proof depends on

- [Projective completion of an affine plane](projective-completion-of-an-affine-plane.md)
- [Desargues's theorem](desargues-configuration-and-theorem.md)
- [Fundamental theorem of projective geometry](../projective-transformations-and-cross-ratio/fundamental-theorem-of-projective-geometry.md)

## Expansion

A complete expansion should factor the Artin–Hilbert coordinatization proof into:

1. Removing a line $\ell_\infty$ to obtain a Desarguesian affine plane $\mathcal{A}$.
2. Defining **dilatations** (collineations sending every line to a parallel line) and **translations** (dilatations with no fixed point, plus the identity), and using affine Desargues to prove the translation group $T$ is abelian and acts simply transitively on $\mathcal{A}$.
3. Defining the **trace-preserving endomorphism ring** $D$ of $T$ and using central Desargues to show every nonzero trace-preserving endomorphism is invertible, making $D$ a division ring and $T$ a $2$-dimensional left $D$-vector space.
4. Constructing the incidence isomorphism between $\Pi$ and $\mathbb{P}(D^3)$ and proving uniqueness of $D$ up to ring isomorphism via the Fundamental Theorem of Projective Geometry.

## Sources

- E. Artin, [*Geometric Algebra*](https://doi.org/10.1002/9781118164518), Interscience, 1957, Ch. II, §§2–7, Theorem 2.16, pp. 54–74.
- R. Hartshorne, *Foundations of Projective Geometry*, W. A. Benjamin, 1967, Ch. 6, Theorem 6.3, pp. 93–101.
