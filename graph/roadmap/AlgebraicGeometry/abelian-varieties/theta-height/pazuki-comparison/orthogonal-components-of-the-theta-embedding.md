# The maps φₓ and φ extend isometrically

Let $A$, $L$, $r$, $K$, the [Moret-Bailly model](../moret-bailly-models/moret-bailly-model.md)
$(\pi \colon \mathcal{A} \to \operatorname{Spec} \mathcal{O}_K, i, \overline{\mathcal{L}}, \varphi,
(\varepsilon_x)_{x \in A_{r^2}})$ and the good choice $(i_x)_x$ be as for the
[isometric extension of a good choice](good-choices-extend-isometrically.md), with $j$ and the
$i_x$ extended to isometric isomorphisms on $\mathcal{A}$ by the
[cubist isometries on a Moret-Bailly model](cubist-extension-of-the-level-r-isomorphisms.md) and
that page. Let $\Gamma$ be a set of representatives of $A_{r^2} / A_r$, and let the maps
$\varphi_x$, $x \in \Gamma$, and $\varphi = \sum_{x \in \Gamma} \varphi_x$ be built from $j$ and
the $i_x$ as for the [maps defined by a good choice](../theta-embeddings/maps-defined-by-a-good-choice.md). Then:

1. $\varphi_x$ and $\varphi$ extend to maps of $\mathcal{O}_K$-modules $\varphi_x \colon \pi_*
   \mathcal{L} \to \pi_* \mathcal{L}^{\otimes r^2}$ and $\varphi \colon (\pi_*
   \mathcal{L})^{\Gamma} \to \pi_* \mathcal{L}^{\otimes r^2}$;
2. $\varphi_x \colon \pi_* \overline{\mathcal{L}} \to \pi_* \overline{\mathcal{L}}^{\otimes r^2}$
   is isometric;
3. for every pair $(x, x') \in \Gamma^2$ with $x \ne x'$ and every embedding $\sigma \colon K \to
   \mathbb{C}$, the images of $\varphi_{x, \sigma}$ and $\varphi_{x', \sigma}$ are orthogonal in
   $\pi_* \overline{\mathcal{L}}_\sigma^{\otimes r^2}$;
4. $\varphi \colon (\pi_* \overline{\mathcal{L}})^{\Gamma} \to \pi_*
   \overline{\mathcal{L}}^{\otimes r^2}$ is isometric, where $(\pi_* \overline{\mathcal{L}})^{\Gamma}$
   is the direct sum of $r^{2g}$ copies of the hermitian line bundle $\pi_* \overline{\mathcal{L}}$.

Pazuki's proof: item 1 follows from the fact that $j$ and the $i_x$ extend to morphisms of schemes
over $\mathcal{A}$, and item 2 from the fact that these extensions are isometric. Item 4 holds by
item 3, which "follows for instance (see [DaPh02] page 656) from the orthogonality of the classical
theta functions with characteristics $\theta_{(m_1, m_2)}(\tau, rz)$".

## Expansion

The [theta functions with characteristics](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md) specialize at $(m_1,m_2)=(0,0)$ to the Riemann theta function $\vartheta(z;\tau)$. The [analytic orthogonality lemma](theta-characteristic-orthogonality.md) gives pairwise vanishing of the Gaussian-weighted Haar pairings for distinct level-$r$ characteristics. To deduce item 3, for each embedding $\sigma$ identify the image lines of the $\varphi_{x,\sigma}$ with lines spanned by $\theta_{(m_1,m_2)}(\tau,rz)$ in an analytic presentation of the complex line bundle, with distinct characteristics for distinct $x\in\Gamma$. Verify that the presentation identifies the Hermitian $L^2$ pairing induced by the cubist metric and Haar probability measure with the Gaussian-weighted pairing, up to a common positive factor.

## Depends on

- [A good choice of isomorphisms extends isometrically](good-choices-extend-isometrically.md)
- [The cubist isometries on a Moret-Bailly model](cubist-extension-of-the-level-r-isomorphisms.md)
- [Maps from the sections of L to the sections of $L^{\otimes r^2}$ defined by a good choice](../theta-embeddings/maps-defined-by-a-good-choice.md)
- [Moret-Bailly models and MB number fields](../moret-bailly-models/moret-bailly-model.md)

## Proof depends on


- [Riemann Theta](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-theta.md)
- [The theta function with characteristic](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)
- [Orthogonality of theta functions with level-r characteristics](theta-characteristic-orthogonality.md)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>, read in arXiv:0907.1458v2,
  <https://arxiv.org/pdf/0907.1458v2>: Proposition 5.1 (ii), p. 16, and its proof, p. 17; §2.1,
  p. 5 (the theta functions with characteristics). (not read; unverified)
- S. David and P. Philippon, *Minorations des hauteurs normalisées des sous-variétés de variétés
  abéliennes II*, Comment. Math. Helv. 77 (2002), 639–700, p. 656, as cited by Pazuki.
