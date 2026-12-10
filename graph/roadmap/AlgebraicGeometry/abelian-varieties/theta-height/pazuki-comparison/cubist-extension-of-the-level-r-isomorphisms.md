# The cubist isometries on a Moret-Bailly model

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over
$\overline{\mathbb{Q}}$, $L$ a [symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
ample line bundle on $A$ defining a principal [polarization](../../polarization.md), and $r > 0$
an even integer. Let $K$ be a number field and $(\pi \colon \mathcal{A} \to \operatorname{Spec}
\mathcal{O}_K, i, \overline{\mathcal{L}}, \varphi, (\varepsilon_x)_{x \in A_{r^2}})$ a
[Moret-Bailly model](../moret-bailly-models/moret-bailly-model.md) of $(A, L, A_{r^2})$ over $K$,
such that every point $x \in A_{r^2}$ is rational over $K$ and extends to the section
$\varepsilon_x$ of $\pi$, still written $x$. Let $j \colon [r]^* \mathcal{L}_K \to
\mathcal{L}_K^{\otimes r^2}$ be the isomorphism compatible with the rigidification (the cubist
structure rigidifies $\mathcal{L}_K$), as for the
[isomorphisms of a symmetric line bundle under multiplication by r](../theta-embeddings/multiplication-by-r-and-r-torsion-translations.md). Then, as isomorphisms of hermitian line
bundles on $\mathcal{A}$:

1. $j$ extends to an isometric isomorphism $j \colon [r]^* \overline{\mathcal{L}} \to
   \overline{\mathcal{L}}^{\otimes r^2}$;
2. for every $x \in \mathcal{A}_{r^2}(\mathcal{O}_K)$ there is an isometric isomorphism $\tilde i_x
   \colon t_x^* \overline{\mathcal{L}}^{\otimes r^2} \to \overline{\mathcal{L}}^{\otimes r^2}$.

Pazuki obtains both from the cubist structure, in the proof of his Proposition 5.1: "The
existence of a cubist structure on $\overline{\mathcal{L}}$ implies (copy the usual arguments)
that $j$ extends as an hermitian isometric isomorphism between $[r]^\star \overline{\mathcal{L}}
\simeq \overline{\mathcal{L}}^{\otimes r^2}$ and that there exist isometric hermitian isomorphisms
$\tilde i_x \colon t_x^\star \overline{\mathcal{L}}^{\otimes r^2} \to
\overline{\mathcal{L}}^{\otimes r^2}$, $x \in \mathcal{A}_{r^2}(\mathcal{O}_K)$."

## Expansion

This node is still to be broken down. A good expansion states and links the argument by which
the cubist structure of $\overline{\mathcal{L}}$ gives items 1 and 2, the "usual arguments" that
Pazuki asks the reader to copy. Leads, in Moret-Bailly, *Pinceaux de variétés abéliennes*,
Chapitre II:

- Théorème 1.1 (i), p. 40, for a smooth commutative group scheme of finite type $A$ over $S =
  \operatorname{Spec} \Lambda$, $\Lambda$ a discrete valuation ring with fraction field $F$ and
  $\eta = \operatorname{Spec} F$ (§1.0), and the functor of "restriction à la fibre générique"
  $R \colon \mathrm{CUB}(A, \mathbb{G}_{m, S}) \to \mathrm{CUB}(A_\eta, \mathbb{G}_{m, \eta})$
  on cubist $\mathbb{G}_m$-torsors (1.0.1): "(unicité du prolongement cubiste). Le foncteur R
  ci-dessus est pleinement fidèle.";
- Proposition 2.1 ("version archimédienne de 1.1"), p. 48: "Soient A une variété abélienne sur
  $\mathbb{C}$, L un fibré en droites cubiste sur A. Il existe alors une unique norme hermitienne
  $C^\infty$ sur L, notée v, telle que la norme $\mathcal{D}_3(v)$ sur $\mathcal{D}_3(L)$ déduite
  de v coïncide avec la norme évidente déduite de la trivialisation de $\mathcal{D}_3(L)$ donnée
  par la structure cubiste. De plus, v est l'unique norme hermitienne $C^\infty$ sur L, compatible
  à la rigidification à l'origine, et telle que la forme de courbure associée soit invariante par
  translations".

## Depends on

- [Moret-Bailly models and MB number fields](../moret-bailly-models/moret-bailly-model.md), for the
  model and its cubist hermitian line bundle $\overline{\mathcal{L}}$
- [Isomorphisms of a symmetric line bundle under multiplication by r and translation by r-torsion points](../theta-embeddings/multiplication-by-r-and-r-torsion-translations.md),
  for $j$
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for
  symmetric line bundles
- [Polarization](../../polarization.md), for principal polarizations

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>, read in arXiv:0907.1458v2,
  <https://arxiv.org/pdf/0907.1458v2>: §5.1, p. 16 (the model, $j$ and the points $x$), and the
  proof of Proposition 5.1, p. 16 (items 1 and 2).
- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <https://www.numdam.org/item/AST_1985__129__1_0/>: Chapitre II, §1.0 and Théorème 1.1 (i),
  p. 40; Proposition 2.1, p. 48.
