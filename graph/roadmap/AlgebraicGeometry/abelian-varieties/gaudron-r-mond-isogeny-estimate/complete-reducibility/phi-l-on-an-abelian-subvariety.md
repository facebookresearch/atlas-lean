# $\phi_L$ on an abelian subvariety

Let $A$ be an [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a
field $k$, $B$ an [abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md) of $A$ with
inclusion $\imath \colon B \hookrightarrow A$, and $L$ an invertible sheaf on $A$. With $\phi_L \colon
A \to A^\vee$, $\phi_{\imath^* L} \colon B \to B^\vee$ and the dual homomorphism $\imath^\vee \colon
A^\vee \to B^\vee$ of the [dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md) (its items 2 and 3):

1. $\phi_{\imath^* L} = \imath^\vee \circ \phi_L \circ \imath$;
2. if $L$ is ample, then $\imath^* L = L|_B$ is ample on $B$, and the kernel of $\imath^\vee \circ
   \phi_L \circ \imath \colon B \to B^\vee$ is a finite group scheme over $k$.

On points, 1 is $t_b^* \imath^* L \otimes \imath^* L^{-1} = \imath^*(t_{\imath(b)}^* L \otimes
L^{-1})$, as $\imath$ is a homomorphism. In 2, the kernel is that of $\phi_{\imath^* L}$, which is
finite as $\imath^* L$ is ample (item 2 of the dual abelian variety: $\phi_{\imath^* L}$ is then an
isogeny with kernel $K(\imath^* L)$).

## Expansion

This node is still to be broken down. A good expansion states and links:

- the identity $\phi_{f^* L} = f^\vee \circ \phi_L \circ f$ for a homomorphism $f \colon B \to A$ of
  abelian varieties: the Mumford bundle of $f^* L$ on $B \times B$ is the pull-back by $f \times f$
  of that of $L$, as $m \circ (f \times f) = f \circ m$, and the defining property of $f^\vee$ in item
  3 of the dual abelian variety, with the uniqueness in its universal property (item 1), identifies
  the homomorphisms these families define;
- the ampleness of the restriction of an ample invertible sheaf to a closed subvariety (Milne,
  Proposition I.6.6 (b)).

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Quotient of an abelian variety by an abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for abelian subvarieties
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $\phi_L$, $\phi_{\imath^* L}$ and
  $\imath^\vee$

## Proof depends on

- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for the universal property of the Poincaré
  bundle (item 1), the finiteness of the kernel of $\phi_M$ for ample $M$ (item 2) and the defining
  property of dual homomorphisms (item 3)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md), for
  $\imath$ as a homomorphism of abelian varieties

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Proposition 6.6 (b), p. 31; Proposition
  8.1 and its proof, p. 35; the proof of Proposition 10.1, p. 42, where the restriction of $A \to
  B^\vee$ to $B$ is $\lambda_{\mathcal{L}|B}$, with finite kernel as $\mathcal{L}|B$ is ample.
- J. S. Milne, "Abelian varieties", revised version of 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: §12, the proof of Proposition 12.1, p. 19.
