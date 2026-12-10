# Isomorphisms of a symmetric line bundle under multiplication by r and translation by r-torsion points

Let $K$, $A$, $g$, $L$, $r$, $A_n(K)$ and $t_x$ be as for a
[good choice of isomorphisms](good-choice-of-isomorphisms.md). Then:

1. there is a unique isomorphism $j \colon [r]^* L \to L^{\otimes r^2}$ compatible with the
   rigidification of $L$;
2. for every $x \in A_r(K)$, the composite

    $$i_x \colon t_x^* L^{\otimes r^2} \xrightarrow{t_x^* j^{-1}} t_x^* [r]^* L \cong ([r] \circ
    t_x)^* L \cong [r]^* L \xrightarrow{j} L^{\otimes r^2}$$

    is a canonical isomorphism;
3. these isomorphisms are compatible: for all $x, y \in A_r(K)$, the composite

    $$t_{x+y}^* L^{\otimes r^2} \cong t_x^* t_y^* L^{\otimes r^2} \xrightarrow{t_x^* i_y} t_x^*
    L^{\otimes r^2} \xrightarrow{i_x} L^{\otimes r^2}$$

    coincides with $i_{x+y}$.

## Depends on

- [Good choice of isomorphisms](good-choice-of-isomorphisms.md), for the setting $K$, $A$, $L$,
  $r$ and $A_n(K)$
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for
  symmetric line bundles
- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over a field

## Proof depends on

- [Theorem of the cube, theorem of the square and the seesaw principle](../../theorem-of-the-cube.md),
  for the theorem of the cube

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), read in
  arXiv:0907.1458v2, <https://arxiv.org/pdf/0907.1458v2>: §2.3.1, p. 7 (the isomorphism $j$ and
  the isomorphisms $i_x$, $x \in A_r(K)$) and p. 8 (their compatibility (1)). The published version
  was not read, and the numbering of §2.3 (Lemma 2.4, Proposition 2.5) was not compared with it.
- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer,
  2004, Corollary 3.6, p. 34, as cited by Pazuki.
