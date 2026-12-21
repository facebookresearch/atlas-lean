# Poincaré's complete reducibility theorem

Let $A$ be an [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a
perfect field $k$. An abelian variety is simple if it is nonzero and has no
[abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md) other than $0$ and itself. Then there
are simple abelian subvarieties $A_1, \dots, A_n$ of $A$ ($n = 0$ when $A = 0$) such that the addition
map

$$A_1 \times \dots \times A_n \to A, \qquad (a_1, \dots, a_n) \mapsto a_1 + \dots + a_n,$$

is an [isogeny](../is-isogeny.md). Grouping isogenous factors, $A$ is isogenous to a product
$\prod_{i=1}^t B_i^{r_i}$ of powers of simple abelian varieties $B_i$ that are pairwise
non-isogenous.

Milne proves the first statement by induction on $\dim A$. If $A$ is $0$ or simple there is nothing
to prove. Otherwise $A$ has an abelian subvariety $B$ with $0 \ne B \ne A$, and, for an ample
invertible sheaf $L$ on $A$, the
[complement of $B$ with respect to $L$](complement-of-an-abelian-subvariety.md) is an abelian
subvariety $B'$ such that $B \times B' \to A$, $(b, b') \mapsto b + b'$, is an isogeny. Then $\dim B
+ \dim B' = \dim A$ with $\dim B > 0$ and $\dim B' > 0$, as $B \ne 0$ and $B \ne A$, so the induction
hypothesis applies to $B$ and $B'$. Simple abelian subvarieties of $B$ and of $B'$ are simple abelian
subvarieties of $A$, and the addition map from their product to $A$ is the composite of the product
of the two addition maps with $B \times B' \to A$; products and composites of isogenies are
isogenies. For the second statement, [isogeny is an equivalence
relation](isogeny-is-an-equivalence-relation-on-abelian-varieties.md): choose one $B_i$ in each class of the $A_j$, with
$r_i$ the number of $A_j$ in its class, and an isogeny $B_i \to A_j$ for each $A_j$ in the class of
$B_i$; their product, followed by the addition map, is an isogeny $\prod_i B_i^{r_i} \to A$.

The reduction in the construction of $B'$ matters in characteristic $p$: the kernel of a
homomorphism need not be reduced, and Milne takes the reduced subscheme of its identity component,
which is an abelian variety when $k$ is perfect; his revised article proves this for an imperfect
field in lemmas after Proposition 12.1, while his course notes take the identity component itself
and remark that this step requires a further proof when $k$ is not perfect. The statement here is
the case of a perfect field, which covers the uses on the pages of the Gaudron–Rémond isogeny
estimate, over number fields and their extensions, for instance
[the bounds for the last minima](../last-minimum-bounds.md).

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Quotient of an abelian variety by an abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for abelian subvarieties
- [Isogeny of abelian schemes](../is-isogeny.md), for isogenies
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md)

## Proof depends on

- [Complement of an abelian subvariety](complement-of-an-abelian-subvariety.md), for the abelian
  subvariety $B'$ and the isogeny $B \times B' \to A$
- [Isogeny is an equivalence relation on abelian varieties](isogeny-is-an-equivalence-relation-on-abelian-varieties.md),
  for the grouping of isogenous factors
- [Identity and composites of isogenies](identity-and-composites-of-isogenies.md), for composites of
  isogenies
- [Abelian varieties are projective](../../rigidity-line-bundles-and-duality/abelian-varieties-are-projective.md), for an ample invertible
  sheaf $L$ on $A$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §10, the definition of simple abelian
  varieties and Proposition 10.1 with its proof and footnote 10, p. 42, and the decomposition $A \sim
  A_1^{n_1} \times \dots \times A_r^{n_r}$, p. 43; $\sim$ is an equivalence relation, p. 42, by
  Remark 8.6, p. 36.
- J. S. Milne, "Abelian varieties", in *Arithmetic Geometry* (Storrs, 1984), Springer, 1986,
  103–150, <https://www.jmilne.org/math/articles/1986b.pdf>: §12, Proposition 12.1 with its proof and
  the decomposition of an abelian variety up to isogeny into powers of nonisogenous simple abelian
  varieties, p. 122.
- J. S. Milne, "Abelian varieties", revised version of 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: §12, Proposition 12.1 with its proof and the lemmas
  after it, pp. 19–20, and the decomposition of an abelian variety up to isogeny into powers of
  nonisogenous simple abelian varieties, p. 20 (the numbering of the revised version is that of the
  published article).
