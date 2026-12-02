# Heights of integral points and base points

Let $K$ be a number field, $S = \operatorname{Spec} \mathcal{O}_K$, $\pi \colon \mathcal{X} \to S$ a
flat quasi-projective integral scheme with smooth generic fibre, $\overline{\mathcal{L}}$ a
hermitian line bundle on $\mathcal{X}$, and $\overline{\mathcal{F}}$ a hermitian vector bundle on
$S$ with $\mathcal{F} \subset \pi_* \mathcal{L}$ whose sections generate $\mathcal{L}_K$, with the
[base-point multiplicities](base-point-multiplicities.md) $\beta_{\mathfrak{p}}$ and $\beta_\sigma$,
the height $h_{\overline{\mathcal{F}}}$ and the morphism $i_K \colon \mathcal{X}_K \to
\mathbb{P}(\mathcal{F}_K)$ defined there. Then for every section $P$ of $\pi$

$$h_{\overline{\mathcal{L}}}(P) = h_{\overline{\mathcal{F}}}(i_K(P_K)) + \frac{1}{[K : \mathbb{Q}]}
\Bigl( \sum_{\mathfrak{p}} \beta_{\mathfrak{p}}(\mathcal{L}, \mathcal{F}, P) \log N\mathfrak{p} +
\sum_{\sigma \colon K \to \mathbb{C}} \beta_\sigma(\overline{\mathcal{L}}, \overline{\mathcal{F}},
P) \Bigr),$$

the first sum over the nonzero prime ideals $\mathfrak{p}$ of $\mathcal{O}_K$.

Pazuki's proof: let $\nu \colon \widetilde{\mathcal{X}} \to \mathcal{X}$ be the blowing up of
$\mathcal{B}_{\mathcal{F}}$ and $E = \nu^*(\mathcal{B}_{\mathcal{F}})$, an effective vertical Cartier
divisor. By the universal property of the blowing up, $i_K$ extends to a morphism $i \colon
\widetilde{\mathcal{X}} \to \mathbb{P}(\mathcal{F})$, and the isomorphism $\mathcal{L}_K \cong
i_K^* \mathcal{O}(1)$ extends to an isometric isomorphism $\nu^* \overline{\mathcal{L}} \cong i^*
\overline{\mathcal{O}(1)} \otimes (\mathcal{O}(E), \lVert \cdot \rVert)$, where $\lVert u
\rVert_\sigma^2 = \sum_i \lVert u_i \rVert_{\overline{\mathcal{L}}, \sigma}^2$ for an orthonormal
basis $(u_i)$ of $\overline{\mathcal{F}}_\sigma$. The section $P$ lifts to a section
$\widetilde{P}$ of $\pi \circ \nu$, as $\nu$ is proper; the arithmetic degree of
$\widetilde{P}^*(\mathcal{O}(E), \lVert \cdot \rVert)$ is $\sum_{\mathfrak{p}}
\beta_{\mathfrak{p}} \log N\mathfrak{p} + \sum_\sigma \beta_\sigma$, since the length of
$\widetilde{P}^* E$ at $\mathfrak{p}$ is that of $P^* \mathcal{B}_{\mathcal{F}}$, and taking
arithmetic degrees in the isometry pulled back by $\widetilde{P}$ gives the formula.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the blowing up of a closed subscheme, its universal property, and the fact that the inverse image
  of the centre is an effective Cartier divisor;
- the isometric isomorphism $\nu^* \overline{\mathcal{L}} \cong i^* \overline{\mathcal{O}(1)} \otimes
  (\mathcal{O}(E), \lVert \cdot \rVert)$, for which Pazuki, in the proof of his Proposition 4.1, cites
  J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J. 82 (1996),
  21–70, 2.4 and 2.5;
- the lifting of sections along a proper birational morphism, and the additivity of the arithmetic
  degree.

## Depends on

- [Base-point multiplicities of a hermitian linear system](base-point-multiplicities.md), for
  $h_{\overline{\mathcal{L}}}$, $h_{\overline{\mathcal{F}}}$, $i_K$ and the multiplicities

## Proof depends on

- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-numbers.md),
  for the additivity of $\widehat{\deg}$ on hermitian line bundles on $S$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Proposition 4.1, p. 35, with its proof, pp. 35–36; the
  numbering agrees with arXiv:0907.1458v2.
