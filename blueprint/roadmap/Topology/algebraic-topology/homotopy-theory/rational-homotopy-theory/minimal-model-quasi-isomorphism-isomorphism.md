# A quasi-isomorphism between nilpotent minimal models

A cohomology isomorphism between finite-type nilpotent minimal Sullivan Q-algebras is an algebra isomorphism. In a minimal-model comparison over a target cdga, the induced comparison isomorphism is determined up to cdga homotopy; uniqueness of its literal representative is not asserted.

## Proof sketch

For a quasi-isomorphism $f:M\to N$, homotopy-class transport gives a cochain-algebra map $g:N\to M$ with $fg\simeq\mathrm{id}_N$ and $gf\simeq\mathrm{id}_M$. The minimal selfmap theorem makes both composites cochain-algebra automorphisms. The maps $L=(gf)^{-1}g$ and $R=g(fg)^{-1}$ are respectively a left and a right inverse of $f$; associativity gives $L=L(fR)=(Lf)R=R$. Hence $f$ is a cochain-algebra isomorphism.

For two ordinary minimal models $\mu:M\to A$ and $\nu:N\to A$ in the stated finite-type nilpotent class, homotopy comparison gives one unique class of $c:M\to N$ with $\nu c\simeq\mu$, and every representative is a quasi-isomorphism. The first part makes each such representative an isomorphism. Thus its homotopy class is unique without claiming a unique literal map. Integer-graded receiving algebras are allowed throughout.

## Depends on

- [Minimal Sullivan algebras](minimal-sullivan-algebra.md)
- [Sullivan homotopy relative to the base](sullivan-model-constructions/homotopy-and-lifting/source-cochain-algebra-homotopy.md)

## Proof depends on

- [A Sullivan quasi-isomorphism has a homotopy inverse](sullivan-model-constructions/homotopy-and-lifting/sullivan-quasi-isomorphism-homotopy-inverse.md)
- [A minimal selfmap homotopic to the identity is an isomorphism](sullivan-model-constructions/minimal-model-comparison/minimal-selfmap-homotopic-identity-isomorphism.md)
- [Homotopy comparison of ordinary minimal models](sullivan-model-constructions/homotopy-and-lifting/ordinary-minimal-model-homotopy-comparison.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.2/Definition 3.1 pp283–284, Corollary 3.6 p285, Corollary 4.2 pp286–287, and §5 ordinary model uniqueness pp288–290. The linked generator/cylinder leaves spell out the triangular comparison proof.
