# Equidimensional fibres of a homomorphism of abelian varieties

Let $\alpha \colon A \to B$ be a [homomorphism](../../../homomorphisms-of-abelian-schemes.md) of
[abelian varieties](../../../abelian-schemes/abelian-scheme.md) over a field $k$. Then, for every closed
point $b$ of $\alpha(A)$,

$$\dim \alpha^{-1}(b) = \dim A - \dim \alpha(A).$$

Milne's proof: $\alpha(A)$ is a [closed subvariety](homomorphism-is-proper-with-closed-image.md) of
$B$, irreducible as the image of $A$, and $\alpha \colon A \to \alpha(A)$ is dominating. By the
[theorem on the dimension of fibres](dimension-of-fibres.md), $\dim \alpha^{-1}(b) \ge \dim A - \dim
\alpha(A)$ for every closed point $b$ of $\alpha(A)$, with equality on a nonempty open subset of
$\alpha(A)$. All the fibres over closed points of $\alpha(A)$ have the same dimension, as they are
[translates of the kernel](fibres-are-translates-of-the-kernel.md) after an extension of scalars, so
equality holds at every closed point of $\alpha(A)$. Milne applies the theorem on the dimension of
fibres over $k$; his notes on algebraic geometry state it over an algebraically closed field. To apply
it as stated, pass to an algebraic closure $\bar{k}$ of $k$: there $A_{\bar{k}}$ and $B_{\bar{k}}$ stay
abelian varieties, and the dimensions of the fibres, of $A$ and of $\alpha(A)$ do not change. No source
cited here states this step.

## Depends on

- [Abelian scheme](../../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Homomorphisms of abelian schemes and commutativity](../../../homomorphisms-of-abelian-schemes.md), for
  homomorphisms of abelian varieties

## Proof depends on

- [A homomorphism of abelian varieties is proper with closed image](homomorphism-is-proper-with-closed-image.md),
  for the closed subvariety $\alpha(A)$ of $B$
- [Fibres of a homomorphism of abelian varieties over its image are translates of the kernel](fibres-are-translates-of-the-kernel.md),
  for the constant dimension of the fibres over $\alpha(A)$
- [Theorem on the dimension of fibres](dimension-of-fibres.md), applied to $\alpha \colon A \to
  \alpha(A)$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Proposition 7.1, p. 32
  ("Therefore the preceding remark shows that, for b ∈ α(A), dim α⁻¹(b) = dim A − dim α(A)").
