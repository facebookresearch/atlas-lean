# Complement of an abelian subvariety

Let $A$ be an [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a
perfect field $k$, $B$ an [abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md) of $A$
with inclusion $\imath \colon B \hookrightarrow A$, and $L$ an ample invertible sheaf on $A$. Let
$\phi_L \colon A \to A^\vee$ and $\imath^\vee \colon A^\vee \to B^\vee$ be the homomorphisms of the
[dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md) (its items 2 and 3), and let

$$B' = \bigl(\operatorname{Ker}(\imath^\vee \circ \phi_L)^0\bigr)_{\mathrm{red}}$$

be the reduced closed subscheme of $A$ on the connected component of $\operatorname{Ker}(\imath^\vee
\circ \phi_L) = (\imath^\vee \circ \phi_L)^{-1}(0)$ that contains $0$. Then:

1. $B'$ is an abelian subvariety of $A$;
2. $B \cap B' = B \times_A B'$ is a finite group scheme over $k$;
3. the addition map $s \colon B \times B' \to A$, $(b, b') \mapsto b + b'$, is an
   [isogeny](../is-isogeny.md), and $\dim B + \dim B' = \dim A$.

Milne's proof: $B'$ is an abelian subvariety by the
[reduced identity component of a closed subgroup](reduced-identity-component-of-a-subgroup.md),
applied to the closed subgroup scheme $\operatorname{Ker}(\imath^\vee \circ \phi_L)$ of $A$, and it has
the underlying space of $\operatorname{Ker}(\imath^\vee \circ \phi_L)^0$, so
$\dim B' \ge \dim A - \dim B^\vee = \dim A - \dim B$ by the
[dimension of the kernel of a homomorphism](dimension-of-the-kernel-of-a-homomorphism.md) and $\dim
B^\vee = \dim B$. As $B' \subset \operatorname{Ker}(\imath^\vee \circ \phi_L)$, the intersection $B
\cap B'$ is a closed subscheme of $\operatorname{Ker}(\imath^\vee \circ \phi_L \circ \imath)$, which is
finite as $\imath^\vee \circ \phi_L \circ \imath = \phi_{\imath^* L}$ for the ample sheaf $\imath^* L$
on $B$ ([$\phi_L$ on an abelian subvariety](phi-l-on-an-abelian-subvariety.md)); this gives 2. The
kernel of $s$ is isomorphic to $B \cap B'$ by $x \mapsto (x, -x)$, so it is finite, the image of $s$,
closed as $B \times B'$ is proper, has dimension $\dim B + \dim B' \ge \dim A$, and $s$ is surjective
as $A$ is irreducible; then $\dim B + \dim B' = \dim A$. A surjective homomorphism of abelian
varieties with finite kernel is proper and flat
([isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), item 1) with finite fibres,
hence finite, so $s$ is an isogeny.

Milne compares the construction with the orthogonal complement $W^\perp$ of a subspace $W$ for a
positive definite form, the kernel of $V \to V^\vee \to W^\vee$: a
[polarization](../../rigidity-line-bundles-and-duality/polarization.md) such as $\phi_L$ plays the part of the form (Remark 10.2).

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Quotient of an abelian variety by an abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for abelian subvarieties
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $A^\vee$, $\phi_L$ and $\imath^\vee$
- [Isogeny of abelian schemes](../is-isogeny.md), for isogenies

## Proof depends on

- [Reduced identity component of a closed subgroup of an abelian variety](reduced-identity-component-of-a-subgroup.md),
  for item 1
- [Dimension of the kernel of a homomorphism of abelian varieties](dimension-of-the-kernel-of-a-homomorphism.md),
  for $\dim B' \ge \dim A - \dim B$
- [$\phi_L$ on an abelian subvariety](phi-l-on-an-abelian-subvariety.md), for the finiteness of the
  kernel of $\imath^\vee \circ \phi_L \circ \imath$
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $\dim B^\vee = \dim B$ (its item 1)
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for a surjective homomorphism
  as proper and flat (its item 1)
- [Finite morphisms are the proper locally quasi-finite morphisms](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md),
  for the finiteness of $s$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Proposition 10.1 and its
  footnote 10, p. 42; Remark 10.2, p. 43.
- J. S. Milne, "Abelian varieties", in *Arithmetic Geometry* (Storrs, 1984), Springer, 1986,
  103–150, <https://www.jmilne.org/math/articles/1986b.pdf>: §12, Proposition 12.1 with its proof,
  p. 122.
- J. S. Milne, "Abelian varieties", revised version of 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: §12, Proposition 12.1 with its proof, p. 19.
