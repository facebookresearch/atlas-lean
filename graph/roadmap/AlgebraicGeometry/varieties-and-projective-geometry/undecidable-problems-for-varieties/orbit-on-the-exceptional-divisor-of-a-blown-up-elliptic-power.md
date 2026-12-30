# The automorphism orbit of a point on the exceptional divisor of a blown-up power of an elliptic curve

Let $E$ be an elliptic curve over $\mathbb Q$ without [complex multiplication](../../elliptic-curves/isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/elliptic-curve-with-complex-multiplication.md) and such that a rational point $P$ of infinite order lies in $E(\mathbb Q)$, let $n \ge 3$, and let $S \subseteq \mathbb Z^n$ be a finite set as on [Affine automorphisms of the integer lattice that preserve a suitable finite set](lattice-automorphisms-preserving-a-finite-subset.md). Let $S' \subseteq E^n$ be the image of $S$ under $(m_1, \dots, m_n) \mapsto (m_1 P, \dots, m_n P)$, let $X$ denote the variety over $\mathbb Q$ obtained from $E^n$ by blowing up the finitely many points of $S'$, and let $\operatorname{Aut} X_{\mathbb C}$ be the group of automorphisms, as a complex variety, of its base change $X_{\mathbb C}$ to $\mathbb C$. The exceptional divisor above the origin is the projectivized tangent space of $E^n$ at the origin, the direct sum of $n$ copies of the tangent line of $E$ at its neutral point; a nonzero tangent vector of $E$ there gives coordinates from the $n$ factors, and hence an identification of the divisor with $\mathbb P^{n-1}$ that does not depend on the choice of the vector. Let $x = (0 : \dots : 0 : 1)$ in these coordinates. Then

$$
\{\sigma x : \sigma \in \operatorname{Aut} X_{\mathbb C}\} = \{(a_1 : \dots : a_{n-1} : a_n) : a_1, \dots, a_n \in \mathbb Z,\ a_n = \pm 1\}.
$$

## Depends on

- [Affine automorphisms of the integer lattice that preserve a suitable finite set](lattice-automorphisms-preserving-a-finite-subset.md)
- [Geometrically reduced variety over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md)
- [Elliptic curve with complex multiplication](../../elliptic-curves/isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/elliptic-curve-with-complex-multiplication.md)

## Proof depends on

- [Affine automorphisms of the integer lattice that preserve a suitable finite set](lattice-automorphisms-preserving-a-finite-subset.md)

## Expansion

A good expansion adds, as separate pages from sources that settle them:

1. that the blowup morphism $X \to E^n$ is the Albanese torsor map of $X$, which the source states without proof (p. 3);
2. that, when $E$ has no complex multiplication, every automorphism of the complex variety $E^n_{\mathbb C}$ has the form $v \mapsto Av + b$ with $A \in \mathrm{GL}_n(\mathbb Z)$ and $b \in E^n(\mathbb C)$, also stated without proof (p. 3);
3. the isomorphism of $\operatorname{Aut} X_{\mathbb C}$ with the group of the lattice lemma and the resulting action on $x$ (§3, pp. 2–3).

## Sources

- B. Poonen, *Automorphisms mapping a point into a subvariety*, Journal of Algebraic Geometry 20(4):785–794, 2011, doi:10.1090/S1056-3911-2011-00543-2; read as arXiv:0902.3571v1, <https://arxiv.org/abs/0902.3571v1>, whose numbering and page numbers are used: §3 (pp. 2–3).
