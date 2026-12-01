# Isometric extension of the theta structure to a Moret-Bailly model

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over
$\overline{\mathbb{Q}}$, $L$ a [symmetric](../../../not-yet-classified/canonical-polarization-data/is-symmetric.md)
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
[theta embedding of level $r$](../theta-structure.md). Then:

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

Pazuki's proof: the cubist structure gives the isometric extension of $j$ and isometric
isomorphisms $\tilde i_x \colon t_x^* \overline{\mathcal{L}}^{\otimes r^2} \to
\overline{\mathcal{L}}^{\otimes r^2}$ for $x \in \mathcal{A}_{r^2}(\mathcal{O}_K)$. Writing $i_x =
\lambda_x \tilde i_x$ with $\lambda_x \in K^\times$, the map $x \mapsto [\lambda_x]$ is a
homomorphism from the finite group $A_{r^2}$ to the torsion-free group $K^\times / \mu_\infty(K)$,
so each $\lambda_x$ is a root of unity and $i_x$ extends isometrically. The maps $\varphi_x$ and
$\varphi$ then extend, and $\varphi_x$ is isometric; $\varphi$ is isometric because the images of
$\varphi_{x, \sigma}$ and $\varphi_{x', \sigma}$ are orthogonal for $x \ne x'$ in $\Gamma$, by the
orthogonality of the theta functions with characteristics $\theta_{(m_1, m_2)}(\tau, rz)$, $m_1,
m_2 \in \{0, \frac{1}{r}, \dots, \frac{r - 1}{r}\}^g$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the isometric extension of $j$ and the existence of the isometries $\tilde i_x$ from the cubist
  structure, which Pazuki obtains by "the usual arguments";
- the orthogonality of the images of the $\varphi_{x, \sigma}$, from the orthogonality of the
  theta functions with characteristics $\theta_{(m_1, m_2)}(\tau, z) = \sum_{n \in \mathbb{Z}^g}
  \exp\bigl( i\pi \, {}^t(n + m_1) \, \tau \, (n + m_1) + 2 i \pi \, {}^t(n + m_1) (z + m_2) \bigr)$,
  $m_1, m_2 \in \mathbb{R}^g$, which for $(m_1, m_2) = (0, 0)$ is the
  [Riemann theta function](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/riemann-theta.md)
  $\vartheta(z; \tau)$ (Pazuki, §2.1, p. 25; in the proof of his Proposition 5.1 Pazuki cites
  David–Philippon,
  *Minorations des hauteurs normalisées des sous-variétés de variétés abéliennes II*, Comment. Math.
  Helv. 77 (2002), 639–700, p. 656).

## Depends on

- [Moret-Bailly models and MB number fields](../moret-bailly-models/moret-bailly-model.md), for the
  model and $\pi_* \overline{\mathcal{L}}$
- [Theta structures of level r and theta embeddings](../theta-structure.md), for $j$, the good
  choices $i_x$, $\varphi_x$ and $\varphi$
- [Is Symmetric](../../../not-yet-classified/canonical-polarization-data/is-symmetric.md), for
  symmetric line bundles
- [Polarization](../../polarization.md), for principal polarizations

## Proof depends on

- [Existence of Moret-Bailly models](../moret-bailly-models/existence-of-moret-bailly-models.md), for
  a model over a field over which a good choice is defined
- [Riemann Theta](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/riemann-theta.md),
  for the theta functions with characteristics and the orthogonality of the images
- [Eq one of finite to units quotient torsion](../../../../GroupTheory/abelian-groups/units-of-a-field-modulo-roots-of-unity/eq-one-of-finite-to-units-quotient-torsi.md),
  for the triviality of $x \mapsto [\lambda_x]$ from $A_{r^2}$ to $K^\times / \mu_\infty(K)$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: §5.1 and Proposition 5.1, p. 38, with its proof, pp. 38–39;
  §2.3.1–§2.3.2, pp. 27–28 (the isomorphisms $j$, $i_x$ and the maps $\varphi_x$, $\varphi$); the
  numbering agrees with arXiv:0907.1458v2.
