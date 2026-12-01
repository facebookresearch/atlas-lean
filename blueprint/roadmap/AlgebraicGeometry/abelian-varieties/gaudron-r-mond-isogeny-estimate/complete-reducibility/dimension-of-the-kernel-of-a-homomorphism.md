# Dimension of the kernel of a homomorphism of abelian varieties

Let $f \colon A \to C$ be a [homomorphism](../../abelian-schemes/homomorphisms-of-abelian-schemes.md) of
[abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$,
$\operatorname{Ker}(f) = f^{-1}(0_C)$ its kernel, a closed subgroup scheme of $A$, and
$\operatorname{Ker}(f)^0$ the connected component of $\operatorname{Ker}(f)$ that contains $0$. Then

$$\dim \operatorname{Ker}(f)^0 \ge \dim A - \dim C.$$

$A$ is irreducible, and every irreducible component of the nonempty fibre $f^{-1}(0_C)$ has dimension
at least $\dim A - \dim C$ by the theorem on the dimension of the fibres of a morphism of varieties;
$\operatorname{Ker}(f)^0$ contains an irreducible component of $\operatorname{Ker}(f)$ through $0$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the irreducibility of an abelian variety, which is smooth and connected over $k$;
- the theorem on the dimension of fibres: for a morphism $f \colon X \to Y$ of varieties over $k$ with
  $X$ irreducible, every irreducible component of a nonempty fibre $f^{-1}(y)$ has dimension at least
  $\dim X - \dim Y$ (Milne cites Theorem 10.9 of his notes on algebraic geometry for this step);
- the connected component of $\operatorname{Ker}(f)$ through $0$ contains every irreducible component
  of $\operatorname{Ker}(f)$ through $0$.

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Homomorphisms of abelian schemes and commutativity](../../abelian-schemes/homomorphisms-of-abelian-schemes.md), for
  homomorphisms of abelian varieties

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Proposition 10.1, p. 42
  ("From (AG 10.9) we know that $\dim B' \ge \dim A - \dim B$").
- J. S. Milne, "Abelian varieties", revised version of 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: §12, the proof of Proposition 12.1, p. 19 ("From the
  theorem on the dimension of fibres of morphisms").
