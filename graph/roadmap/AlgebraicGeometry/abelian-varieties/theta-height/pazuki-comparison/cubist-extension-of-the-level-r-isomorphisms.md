# The cubist isometries on a Moret-Bailly model

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-scheme.md) of dimension $g$ over
$\overline{\mathbb{Q}}$, $L$ a [symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
ample line bundle on $A$ defining a principal [polarization](../../rigidity-line-bundles-and-duality/polarization.md), and $r > 0$
an even integer. Let $K$ be a number field and $(\pi \colon \mathcal{A} \to \operatorname{Spec}
\mathcal{O}_K, i, \overline{\mathcal{L}}, \varphi, (\varepsilon_x)_{x \in A_{r^2}})$ a
[Moret-Bailly model](../moret-bailly-models/moret-bailly-model.md) of $(A, L, A_{r^2})$ over $K$,
such that every point $x \in A_{r^2} = A_{r^2}(\overline{\mathbb{Q}})$ is rational over $K$ and extends to the section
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

The cube-bundle identity supplies the underlying line-bundle recurrence for the multiplication argument. The remaining steps are:

- For item 1, explain how the cubist trivialization turns the recurrence into the canonical multiplication formula of Moret-Bailly, Chapter I, Proposition 5.5. Show how generic-fiber symmetry gives the required cubist symmetry isomorphism on the model and identify the resulting multiplication isomorphism with the rigidified $j$.
- At finite places, establish and apply Moret-Bailly, Chapter II, §1.0 and Theorem 1.1(i), p. 40: for a smooth commutative group scheme of finite type over $S=\operatorname{Spec}\Lambda$, with $\Lambda$ a discrete valuation ring and $\eta$ its generic point, restriction of cubist $\mathbb{G}_m$-torsors to the generic fiber is fully faithful. Explain how the local extensions assemble on the model. For item 2, give the separate construction of an integral translation isomorphism for every section killed by $[r^2]$, including those not killed by $[r]$; full faithfulness alone does not supply a cubist structure on a translated bundle.
- At the archimedean places, establish and apply Moret-Bailly, Chapter II, Proposition 2.1, p. 48: a cubist line bundle on a complex abelian variety has a unique smooth Hermitian norm for which the cube trivialization is an isometry. It is also the unique smooth Hermitian norm for which the rigidification at the origin is an isometry and the curvature form is translation-invariant. Use this characterization to verify the isometry in item 1 and explain the normalization that makes the integral translation isomorphisms in item 2 isometric.

## Depends on

- [Moret-Bailly models and MB number fields](../moret-bailly-models/moret-bailly-model.md)
- [Isomorphisms of a symmetric line bundle under multiplication by r and translation by r-torsion points](../theta-embeddings/multiplication-by-r-and-r-torsion-translations.md)
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)

## Proof depends on

- [The cube-bundle identity for consecutive multiplication maps](cube-bundle-multiplication-recurrence.md)

## Sources


- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>, read in arXiv:0907.1458v2,
  <https://arxiv.org/pdf/0907.1458v2>: §5.1, p. 16 (the model, $j$ and the points $x$), and the
  proof of Proposition 5.1, p. 16 (items 1 and 2). (not read; unverified)
- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <https://www.numdam.org/item/AST_1985__129__1_0/>: Chapitre II, §1.0 and Théorème 1.1 (i),
  p. 40; Proposition 2.1, p. 48.
- L. Moret-Bailly, Pinceaux de variétés abéliennes, Astérisque 129 (1985), https://www.numdam.org/item/AST_1985__129__1_0/: Chapter I, §2.1, (2.1.1), p. 14, and Proposition 5.5 with Lemma 5.5.1, pp. 29–30.

