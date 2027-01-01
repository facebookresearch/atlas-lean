# Base points of Moret-Bailly models

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over $\overline{\mathbb{Q}}$, $L$ a
symmetric ample line bundle on $A$, $F$ a finite subset of $A(\overline{\mathbb{Q}})$, and $(\pi
\colon \mathcal{A} \to \operatorname{Spec} \mathcal{O}_K, i, \overline{\mathcal{L}}, \varphi,
(\varepsilon_P)_{P \in F})$ a [Moret-Bailly model](moret-bailly-model.md) of $(A, L, F)$ over a
number field $K$. For an integer $n \ge 1$, let $\mathcal{A}^{[n]}$ be the smallest open subgroup
scheme of $\mathcal{A}$ containing $K(\mathcal{L}_{\overline{\mathbb{Q}}}^{\otimes n})$, the finite
subgroup of the $x$ with $t_x^* \mathcal{L}_{\overline{\mathbb{Q}}}^{\otimes n} \cong
\mathcal{L}_{\overline{\mathbb{Q}}}^{\otimes n}$. If $n$ is even and the closure of
$K(\mathcal{L}_{\overline{\mathbb{Q}}}^{\otimes n})$ in $\mathcal{A}$ is finite over
$\operatorname{Spec} \mathcal{O}_K$, then the global sections $H^0(\mathcal{A},
\mathcal{L}^{\otimes n})$ generate $\mathcal{L}^{\otimes n}$ over $\mathcal{A}^{[n]}$.

## Depends on

- [Moret-Bailly models and MB number fields](moret-bailly-model.md)
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for the group
  $K(\mathcal{L}_{\overline{\mathbb{Q}}}^{\otimes n})$
- [Abelian Scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)

## Proof depends on

- [Restriction of the direct image of a symmetric cubist line bundle](restriction-of-the-direct-image-of-a-symmetric-cubist-line-bundle.md),
  for Moret-Bailly's restriction isomorphisms (VI, Theorem 3.4)
- [Global generation on an open subgroup over a discrete valuation ring](global-generation-over-a-discrete-valuation-ring.md),
  for generation by sections on the open subgroup itself (VI, Proposition 2.2)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  Definition 3.1, p. 32; Theorem 3.4 (i), (vi) and the proof of (vi), pp. 33–34, citing
  Moret-Bailly, reference [20], p. 48 (not read; unverified).
- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <https://www.numdam.org/item/AST_1985__129__1_0/>: VI, Theorem 3.4, p. 142, and Proposition 2.2,
  p. 134.

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Theorem 3.4 (vi), p. 34, with its proof reference on p. 34;
  the numbering agrees with arXiv:0907.1458v2. (not read; unverified)
