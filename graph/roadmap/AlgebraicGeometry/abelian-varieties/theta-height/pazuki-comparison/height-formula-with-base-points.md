# Heights of integral points with base points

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

Pazuki's proof: let $\nu \colon \widetilde{\mathcal{X}} \to \mathcal{X}$, $E$ and $i \colon
\widetilde{\mathcal{X}} \to \mathbb{P}(\mathcal{F})$ be as for the
[blow-up of the base points](blow-up-of-the-base-points-of-a-linear-system.md), and let
$\widetilde{P}$ be a section of $\pi \circ \nu$ which
[lifts](lift-of-a-section-to-the-blow-up-of-the-base-points.md) $P$. By the definitions of
$h_{\overline{\mathcal{L}}}$ and $h_{\overline{\mathcal{F}}}$,

$$[K : \mathbb{Q}] \, h_{\overline{\mathcal{L}}}(P) = \widehat{\deg} \, P^* \overline{\mathcal{L}}
= \widehat{\deg} \, \widetilde{P}^* \nu^* \overline{\mathcal{L}}$$

and

$$[K : \mathbb{Q}] \, h_{\overline{\mathcal{F}}}(i_K(P_K)) = \widehat{\deg} \, (i \circ
\widetilde{P})^* \overline{\mathcal{O}(1)} = \widehat{\deg} \, \widetilde{P}^* i^*
\overline{\mathcal{O}(1)}.$$

Together with the
[arithmetic degree of the exceptional bundle](arithmetic-degree-of-the-exceptional-bundle-at-a-section.md)
$\widehat{\deg} \, \widetilde{P}^*(\mathcal{O}(E), \lVert \cdot \rVert)$, these relations and the
[isometric isomorphism](isometric-splitting-on-the-blow-up-of-the-base-points.md) $\nu^*
\overline{\mathcal{L}} \cong i^* \overline{\mathcal{O}(1)} \otimes (\mathcal{O}(E), \lVert \cdot
\rVert)$ imply the formula.

## Depends on

- [Base-point multiplicities of a hermitian linear system](base-point-multiplicities.md), for
  $h_{\overline{\mathcal{L}}}$, $h_{\overline{\mathcal{F}}}$, $i_K$ and the multiplicities

## Proof depends on

- [The pulled-back bundle on the blow-up of the base points](isometric-splitting-on-the-blow-up-of-the-base-points.md),
  for the isometric isomorphism $\nu^* \overline{\mathcal{L}} \cong i^* \overline{\mathcal{O}(1)}
  \otimes (\mathcal{O}(E), \lVert \cdot \rVert)$
- [Lifting a section to the blow-up of the base points](lift-of-a-section-to-the-blow-up-of-the-base-points.md),
  for $\widetilde{P}$
- [The arithmetic degree of the exceptional bundle at a section](arithmetic-degree-of-the-exceptional-bundle-at-a-section.md),
  for $\widehat{\deg} \, \widetilde{P}^*(\mathcal{O}(E), \lVert \cdot \rVert)$
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md),
  for $\widehat{\deg}$ on hermitian line bundles on $S$
- [The blow-up of the base points of a hermitian linear system](blow-up-of-the-base-points-of-a-linear-system.md),
  for $\nu$, $E$ and $i$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Proposition 4.1, p. 35, with its proof, pp. 35–36; the
  numbering agrees with arXiv:0907.1458v2, §4.1, p. 14 there (Proposition 4.1; equations (8) and
  (9), "[K : Q]h_L(P) = deĝ P⋆L̄ = deĝ P̃⋆ν⋆L̄" and "[K : Q]h_F̌(P_K) = deĝ(i ◦ P̃)⋆Ō_F̌(1) = deĝ
  P̃⋆i⋆Ō_F̌(1) (this follows from the definitions of h_L and h_F̌)"; "Together with relation (10),
  the relations (7), (8) and (9) imply the assertion of Proposition 4.1, which is thus proved."). (not read; unverified)
