# Restriction of the direct image of a symmetric cubist line bundle

Let $S$ be a locally Noetherian scheme and $U \subseteq S$ a dense open subscheme. Assume that
$\mathcal{O}_{S,s}$ is normal for every $s \in S \setminus U$. Let $f \colon A \to S$ be a smooth
separated commutative group scheme of finite type whose fibrewise identity components are extensions
of abelian varieties by tori. Suppose $A_U \to U$ is an abelian scheme.

Let $L$ be a cubist line bundle on $A$ such that $L_U$ is ample relative to $U$. Its cubist
structure is a trivializing section of the [cube bundle](../pazuki-comparison/cube-bundle-of-a-line-bundle.md)
invariant under permutations of the variables and satisfying the $2$-cocycle condition in the first
two. Assume $L$ is **symmetric**: there is an isomorphism $L \cong [-1]_A^*L$ respecting the cubist
structures, where $[-1]_A$ is inversion. Call $L$ **totally symmetric** if after some faithfully flat
base change $U' \to U$ there is a cubist line bundle $M$ on $A_{U'}$ with
$L_{U'} \cong M \otimes [-1]_{A_{U'}}^*M$.

Write $K(L)$ for the flat quasi-finite closed subgroup scheme of $A$ extending the kernel of
$A_U \to A_U^\vee$, $x \mapsto [t_x^*L_U \otimes L_U^{-1}]$, where $t_x$ is translation by $x$
and $A_U^\vee$ is the dual abelian scheme. For each integer $n \ge 1$ let $A^{[n]}$ be the smallest
open subgroup scheme of $A$ containing $K(L^{\otimes n}) = [n]_A^{-1}(K(L))$, with $[n]_A$
multiplication by $n$ on $A$. Write $f^{[n]} = f|_{A^{[n]}}$. The following maps of direct images
on $S$ restrict sections over $f^{-1}(V)$ to $f^{-1}(V) \cap A^{[n]}$ for each open $V \subseteq S$.

1. If $K(L^{\otimes 2})$ is finite over $S$, restriction gives an isomorphism
   $f_*L \xrightarrow{\sim} (f^{[2]})_*(L|_{A^{[2]}})$.
2. If $K(L)$ is finite over $S$ and $L$ is totally symmetric, restriction gives an isomorphism
   $f_*L \xrightarrow{\sim} (f^{[1]})_*(L|_{A^{[1]}})$.

## Expansion

State and link the construction of $K(L)$ in IV, Theorem 2.4, as used in VI, §3.0, and the
restriction results over a discrete valuation ring in VI, Theorem 2.4 and Corollary 2.4.1.
Separate out VI, Lemma 3.4.3 on restriction of the direct image to a schematically dense open
and to an open whose complement has local rings of depth at least two.

## Depends on

- [Locally Noetherian schemes](../../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/locally-noetherian-schemes/statement.md)
- [Normal domain](../../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md), for the local rings outside $U$
- [Semistable reduction theorem for abelian varieties](../../semistable-reduction-theorem.md), for the definition of a semi-abelian variety
- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Dual abelian scheme](../../abelian-schemes/dual-abelian-scheme.md), for the relative Picard functor and $A_U^\vee$
- [The cube bundle of a line bundle](../pazuki-comparison/cube-bundle-of-a-line-bundle.md)
- [Is Ample Line](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md), for ampleness over affine opens of $U$
- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md), for $K(L)$ and the cover in total symmetry

## Proof depends on

- [Localization at a height-one prime is a DVR](../../../../RingTheory/valuation-rings/discrete-valuation-rings-at-height-one-primes/is-discrete-valuation-ring-of-height-eq.md), for points of codimension one outside $U$
- [A normal Noetherian local domain of dimension at least two has depth at least two](../../../../RingTheory/local-rings/depth-and-regular-sequences/two-le-depth-of-is-integrally-closed.md), for the depth condition away from $U$ in higher codimension

## Sources

- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <https://www.numdam.org/item/AST_1985__129__1_0/>: VI, §3.0, pp. 140–141, Definition 3.2,
  p. 141, §3.3 and Theorem 3.4 (i)–(ii), p. 142, with Lemma 3.4.3 and the proof, pp. 142–143;
  VI, Theorem 2.4 and Corollary 2.4.1, p. 136; I, Definition 2.4.5, p. 19, and (4.1)–(4.2),
  pp. 25–26; II, Definitions 1.2.4, 1.2.7 and 3.1, pp. 46, 47 and 50; IV, Theorem 2.4 (i),
  pp. 88–89.
