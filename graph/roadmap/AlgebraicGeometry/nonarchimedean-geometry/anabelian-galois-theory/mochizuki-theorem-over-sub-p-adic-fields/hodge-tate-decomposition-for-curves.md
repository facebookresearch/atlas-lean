# Hodge–Tate decomposition of the first cohomology of a curve

Let $K$ be a $p$-adic field, that is, a complete discretely valued field of characteristic $0$ whose residue
field is perfect of characteristic $p$. Let $\overline{K}$ be an algebraic closure, $G_K$ its Galois group over $K$ and
$C$ its completion, and let $C(i)$ be the Tate twists of $C$. Let $X$ be a smooth proper geometrically
connected curve over $K$.

**Theorem (Faltings).** There is an isomorphism of $C$-vector spaces with a semilinear action of $G_K$,

$$C \otimes_{\mathbb{Q}_p} H^1_{\mathrm{\acute{e}t}}(X_{\overline{K}}, \mathbb{Q}_p) \cong \bigl(C \otimes_K H^1(X, \mathcal{O}_X)\bigr) \oplus \bigl(C(-1) \otimes_K H^0(X, \Omega^1_{X/K})\bigr),$$

where $G_K$ acts diagonally on the left and through $C$ and $C(-1)$ on the right. It is natural for the
dominant $K$-morphisms $X' \to X$ between such curves, with the pullback of differentials.

## Expansion

A good expansion starts by checking the statement, with its naturality, against the theorem of the source below, which covers smooth proper schemes and all degrees. This node is
still to be broken down; the expansion then states and links:

- the comparison over $K$ with its naturality; for smooth proper schemes over $\mathbb{Q}_p$ the page
  [Hodge Tate Comparison](../../../p-adic-cohomology/hodge-tate-comparison/hodge-tate-comparison.md) states an
  equivariant isomorphism, without naturality;
- the splitting of the two-step filtration on the first cohomology, which is unique, with $H^1(G_K, C(1)) = 0$ and $H^0(G_K, C(1)) = 0$.

## Depends on

- [Cyclotomic character and Tate twists](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $C(i)$
- [The étale fundamental group and first étale cohomology with finite coefficients](../../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  for étale cohomology

## Proof depends on

- [Tate–Sen theorem on the Galois cohomology of C(i)](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/tate-sen-theorem.md),
  for the splitting
- [Hodge Tate Comparison](../../../p-adic-cohomology/hodge-tate-comparison/hodge-tate-comparison.md), for
  $K = \mathbb{Q}_p$

## Sources

- Olivier Brinon and Brian Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version,
  2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: Theorem 2.2.3, p. 13, for smooth proper schemes over a
  $p$-adic field and all degrees.
