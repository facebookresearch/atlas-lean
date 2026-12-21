# Fibres of a homomorphism of abelian varieties over its image are translates of the kernel

Let $\alpha \colon A \to B$ be a [homomorphism](../../../homomorphisms-of-abelian-schemes.md) of
[abelian varieties](../../../abelian-schemes/abelian-scheme.md) over a field $k$, with kernel
$\operatorname{Ker}(\alpha) = \alpha^{-1}(0_B)$. Let $b$ be a closed point of $\alpha(A)$, with residue
field $k(b)$. Then there is a field extension $K$ of $k(b)$ such that a translation of $A_K$ maps
$\operatorname{Ker}(\alpha)_K$ isomorphically onto the fibre $\alpha^{-1}(b)_K$. In particular all
fibres of $\alpha$ over closed points of $\alpha(A)$ have the same dimension,
$\dim \operatorname{Ker}(\alpha)$.

Milne's proof: translation by a point $a$ of $A$ with $\alpha(a) = b$, which has coordinates in some
extension $K$ of $k(b)$, carries $\operatorname{Ker}(\alpha)_K$ onto $\alpha^{-1}(b)_K$, as $\alpha$ is
a homomorphism; Milne writes that $t_b$ "defines an isomorphism of $\alpha^{-1}(0)_{k(b)} \to
\alpha^{-1}(b)$", and concludes that up to an extension of scalars all these fibres are isomorphic.

## Depends on

- [Abelian scheme](../../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Homomorphisms of abelian schemes and commutativity](../../../homomorphisms-of-abelian-schemes.md), for
  homomorphisms of abelian varieties

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Proposition 7.1, p. 32
  ("For any point b ∈ α(A), t_b defines an isomorphism of α⁻¹(0)_{k(b)} → α⁻¹(b). Thus, up to an
  extension of scalars, all fibres of the map α over points of α(A) are isomorphic. In particular,
  they have the same dimension").
