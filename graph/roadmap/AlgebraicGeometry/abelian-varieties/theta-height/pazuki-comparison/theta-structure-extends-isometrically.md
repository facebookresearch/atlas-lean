# Isometric extension of the theta structure to a Moret-Bailly model

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over
$\overline{\mathbb{Q}}$, $L$ a [symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
ample line bundle on $A$ defining a principal [polarization](../../polarization.md), and $r > 0$
an even integer. Let $K$ be a number field, $(\pi \colon \mathcal{A} \to \operatorname{Spec}
\mathcal{O}_K, i, \overline{\mathcal{L}}, \varphi, (\varepsilon_x)_{x \in A_{r^2}})$ a
[Moret-Bailly model](../moret-bailly-models/moret-bailly-model.md) of $(A, L, A_{r^2})$ over $K$,
such that every point $x \in A_{r^2}$ is rational over $K$ and extends to the section
$\varepsilon_x$ of $\pi$, still written $x$. Let $j \colon [r]^* \mathcal{L}_K \to
\mathcal{L}_K^{\otimes r^2}$ be the isomorphism compatible with the rigidification (the cubist
structure rigidifies $\mathcal{L}_K$), let $(i_x \colon t_x^* \mathcal{L}_K^{\otimes r^2} \to
\mathcal{L}_K^{\otimes r^2})_{x}$ be a good choice of isomorphisms, defined over $K$, and let
$\varphi_x$ and $\varphi = \sum_{x \in \Gamma} \varphi_x$ be the maps built from them, for a set
$\Gamma$ of representatives of $A_{r^2} / A_r$, as for the
[maps defined by a good choice](../theta-embeddings/maps-defined-by-a-good-choice.md). Then:

1. $j$ and the $i_x$ extend to isometric isomorphisms of hermitian line bundles $j \colon [r]^*
   \overline{\mathcal{L}} \to \overline{\mathcal{L}}^{\otimes r^2}$ and $i_x \colon t_x^*
   \overline{\mathcal{L}}^{\otimes r^2} \to \overline{\mathcal{L}}^{\otimes r^2}$ on $\mathcal{A}$;
2. $\varphi_x$ and $\varphi$ extend to isometric maps of hermitian vector bundles $\varphi_x
   \colon \pi_* \overline{\mathcal{L}} \to \pi_* \overline{\mathcal{L}}^{\otimes r^2}$ and
   $\varphi \colon (\pi_* \overline{\mathcal{L}})^{\Gamma} \to \pi_*
   \overline{\mathcal{L}}^{\otimes r^2}$, where $(\pi_* \overline{\mathcal{L}})^{\Gamma}$ is the
   orthogonal direct sum of $r^{2g}$ copies of $\pi_* \overline{\mathcal{L}}$.

Pazuki states the construction of the theta embedding over a field over which the points of order
dividing $r^2$ are rational; a good choice need not be defined over such a field (see the theta
embedding page), and $K$ is taken large enough for one to be, which the
[existence of Moret-Bailly models](../moret-bailly-models/existence-of-moret-bailly-models.md)
over any finite extension allows.

Pazuki proves item 1 for $j$ as in
[the cubist isometries on a Moret-Bailly model](cubist-extension-of-the-level-r-isomorphisms.md)
and for the $i_x$ as in
[a good choice of isomorphisms extends isometrically](good-choices-extend-isometrically.md), and
item 2 as in [the maps φₓ and φ extend isometrically](orthogonal-components-of-the-theta-embedding.md).

## Depends on

- [Moret-Bailly models and MB number fields](../moret-bailly-models/moret-bailly-model.md), for the
  model and $\pi_* \overline{\mathcal{L}}$
- [Isomorphisms of a symmetric line bundle under multiplication by r and translation by r-torsion points](../theta-embeddings/multiplication-by-r-and-r-torsion-translations.md),
  for $j$
- [Good choice of isomorphisms](../theta-embeddings/good-choice-of-isomorphisms.md), for the good
  choices $i_x$
- [Maps from the sections of L to the sections of $L^{\otimes r^2}$ defined by a good choice](../theta-embeddings/maps-defined-by-a-good-choice.md),
  for $\varphi_x$ and $\varphi$
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for
  symmetric line bundles
- [Polarization](../../polarization.md), for principal polarizations

## Proof depends on

- [The cubist isometries on a Moret-Bailly model](cubist-extension-of-the-level-r-isomorphisms.md),
  for the isometric extension of $j$
- [A good choice of isomorphisms extends isometrically](good-choices-extend-isometrically.md), for
  the isometric extensions of the $i_x$
- [The maps φₓ and φ extend isometrically](orthogonal-components-of-the-theta-embedding.md), for
  item 2
- [Existence of Moret-Bailly models](../moret-bailly-models/existence-of-moret-bailly-models.md), for
  a model over a field over which a good choice is defined

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: §5.1 and Proposition 5.1, p. 38, with its proof, pp. 38–39;
  §2.3.1–§2.3.2, pp. 27–28 (the isomorphisms $j$, $i_x$ and the maps $\varphi_x$, $\varphi$); the
  numbering agrees with arXiv:0907.1458v2, <https://arxiv.org/pdf/0907.1458v2>, where §5.1,
  Proposition 5.1 and its proof are on pp. 16–17.
