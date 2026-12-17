# Dimension of the kernel of a homomorphism of abelian varieties

Let $f \colon A \to C$ be a [homomorphism](../../homomorphisms-of-abelian-schemes.md) of
[abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$,
$\operatorname{Ker}(f) = f^{-1}(0_C)$ its kernel, a closed subgroup scheme of $A$, and
$f(A)$ its image, a closed subvariety of $C$. Then, for every point $c$ of $f(A)$,

$$\dim f^{-1}(c) = \dim A - \dim f(A).$$

In particular, taking $c = 0_C$, $\dim \operatorname{Ker}(f) = \dim A - \dim f(A)$.
(Milne 2008, Chapter I, §7, in the proof of Proposition 7.1.)

## Expansion

- Prove that $f(A)$ is a closed subvariety of $C$ (used without proof in Milne, 2008, Chapter I, Section 7, proof of Proposition 7.1, citing J. S. Milne, *Algebraic Geometry*, v5.10 (2008), 7.3c).
- For each $c\in f(A)$ choose a field extension $L/k(c)$ over which the nonempty fibre has a point $a$. Prove that translation by $a$ identifies $\operatorname{Ker}(f)\times_k L$ with $f^{-1}(c)\times_{k(c)} L$. No point over $k(c)$ itself is required (compare Milne, 2008, Chapter I, Section 7, proof of Proposition 7.1) (not read; unverified).
- Use invariance of dimension under field extension to prove that all fibres $f^{-1}(c)$ of $f$ over points $c$ of $f(A)$ have the same dimension (Milne, 2008, Chapter I, Section 7, proof of Proposition 7.1).
- Prove that $\dim f^{-1}(c) \ge \dim A - \dim f(A)$ for every point $c$ of $f(A)$ (used without proof in Milne, 2008, Chapter I, Section 7, proof of Proposition 7.1, citing J. S. Milne, *Algebraic Geometry*, v5.10 (2008), 10.9).
- Prove that $\dim f^{-1}(c) = \dim A - \dim f(A)$ for every point $c$ of some nonempty open subset of $f(A)$ (used without proof in Milne, 2008, Chapter I, Section 7, proof of Proposition 7.1, citing J. S. Milne, *Algebraic Geometry*, v5.10 (2008), 10.9).

This node is still to be broken down. A good expansion states and links:

- the irreducibility of an abelian variety, which is smooth and connected over $k$;
- the theorem on the dimension of fibres: for a morphism $f \colon X \to Y$ of varieties over $k$ with
  $X$ irreducible, every irreducible component of a nonempty fibre $f^{-1}(y)$ has dimension at least
  $\dim X - \dim Y$ (Milne cites Theorem 10.9 of his notes on algebraic geometry for this step);
- its complement for a dominant morphism of irreducible varieties: equality holds for the fibres over
  the points of a nonempty open subset of $Y$ (Milne takes this from the same result);
- the inequality $\dim \operatorname{Ker}(f)^0 \ge \dim A - \dim C$, where $\operatorname{Ker}(f)^0$ is the
  connected component of $\operatorname{Ker}(f)$ that contains $0$, derived from the statement (no cited source
  states it for an arbitrary homomorphism): $\dim f(A) \le \dim C$, and the irreducible components of the
  group scheme $\operatorname{Ker}(f)$ all have the same dimension.

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md), for
  homomorphisms of abelian varieties

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §7, the proof of Proposition 7.1, p. 32
  ("Because $A$ is complete, $\alpha(A)$ is a closed subvariety of $B$ (AG 7.3c)"; "Therefore the
  preceding remark shows that, for $b \in \alpha(A)$, $\dim \alpha^{-1}(b) = \dim A - \dim \alpha(A)$"
  (display set inline); Milne's $\alpha \colon A \to B$ is the page's $f \colon A \to C$).
- J. S. Milne, "Abelian varieties", revised version of 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: §8, p. 12 (the kernel of a homomorphism $f \colon A \to B$
  "is a closed subgroup scheme of $A$ of finite type over $k$"; the proof of Proposition 8.1: "As $f(A)$
  is closed in $B$, the equivalence of the first three statements follows from the theorem on the
  dimension of fibres of morphisms").
