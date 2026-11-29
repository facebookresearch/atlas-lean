# Poincaré's complete reducibility theorem over an algebraically closed field

Let $A$ be an [abelian variety](../../../not-yet-classified/abelian-schemes/abelian-scheme.md) over an algebraically closed field $k$. An
[abelian subvariety](../../../abelian-varieties/quotient-by-an-abelian-subvariety.md) of $A$ is a closed subgroup scheme
that is itself an abelian variety, and $A$ is *simple* if it is nonzero and its only abelian
subvarieties are $0$ and $A$.

1. For every abelian subvariety $B$ of $A$ there is an abelian subvariety $B'$ of $A$ such that
   $B \cap B'$ is finite and $B + B' = A$, that is, such that
   $(b, b') \mapsto b + b' \colon B \times B' \to A$ is an
   [isogeny](../../../abelian-varieties/isogenies-of-abelian-schemes.md).
2. Hence, for $A \ne 0$, there are simple abelian subvarieties $A_1, \dots, A_n$ of $A$ such that
   $(a_1, \dots, a_n) \mapsto a_1 + \dots + a_n \colon A_1 \times \dots \times A_n \to A$ is an
   isogeny.

Milne states 1 and 2 over any field: 1 is Proposition 12.1 of his 1986 survey, and 2 is
Proposition I.10.1 of his notes, which observe that when $k$ is not perfect it remains to check that
the abelian variety $B'$ of the proof is geometrically reduced. Here $k$ is algebraically closed,
where that question does not arise.

## Expansion

This node is still to be broken down. A good expansion states and links:

- for an ample line bundle $L$ on $A$ and the inclusion $i \colon B \to A$, the homomorphism
  $i^\vee \circ \varphi_L \colon A \to B^\vee$, whose restriction to $B$ is $\varphi_{L|_B}$
  ([Dual abelian variety](../../../abelian-varieties/dual-abelian-variety.md), items 2 and 3);
- that the reduced connected component through $0$ of its kernel is an abelian subvariety $B'$ of
  dimension at least $\dim A - \dim B$ (Milne refers to his *Algebraic Geometry*, 10.9, for the
  dimension of the fibres);
- that $B \cap B'$ is finite, as $\varphi_{L|_B}$ is an isogeny for the ample $L|_B$
  ([Dual abelian variety](../../../abelian-varieties/dual-abelian-variety.md), item 2), so that $B \times B' \to A$, with
  finite kernel and $\dim B + \dim B' \ge \dim A$, is an isogeny;
- induction on $\dim A$ for 2, with the composite of isogenies an isogeny.

## Depends on

- [Abelian scheme](../../../not-yet-classified/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Quotient of an abelian variety by an abelian subvariety](../../../abelian-varieties/quotient-by-an-abelian-subvariety.md),
  for abelian subvarieties
- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-of-abelian-schemes.md), for isogenies

## Proof depends on

- [Dual abelian variety](../../../abelian-varieties/dual-abelian-variety.md), for $\varphi_L$, an isogeny when $L$ is ample
  (its item 2), and for dual homomorphisms (its item 3)

## Sources

- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, Proposition 12.1 and its proof, p. 122, and the definition of simple abelian varieties after
  it.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Proposition 10.1 and its proof, with
  footnote 10, p. 42.
