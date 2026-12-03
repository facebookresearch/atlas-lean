# Heights of integral points through the theta embedding

Let $A$, $L$, $r$, the number field $K$, the
[Moret-Bailly model](../moret-bailly-models/moret-bailly-model.md) $(\pi \colon \mathcal{A} \to
\operatorname{Spec} \mathcal{O}_K, i, \overline{\mathcal{L}}, \varphi, (\varepsilon_x)_{x \in
A_{r^2}})$, the good choice $(i_x)$ and $\Gamma$ be as for the
[isometric extension of the theta structure](isometric-extension-of-the-theta-structure.md), and
let $\Theta \colon \mathcal{A}_K \to \mathbb{P}_K^{r^{2g} - 1}$ be the
[theta embedding](../theta-structure.md) they define. Let $\overline{\mathcal{F}} = (\pi_*
\overline{\mathcal{L}})^{\Gamma}$, a sub-$\mathcal{O}_K$-module of $\pi_*
\mathcal{L}^{\otimes r^2}$ through $\varphi$ with $\mathcal{F}_K = \pi_* \mathcal{L}_K^{\otimes
r^2}$. Then for every section $P$ of $\pi$

$$h_{\overline{\mathcal{L}}^{\otimes r^2}}(P) = h_2(\Theta(P_K)) - \frac{1}{2}
h_F^{\mathrm{Del}}(A) - \frac{g}{4} \log(2\pi) + \frac{1}{[K : \mathbb{Q}]} \Bigl( \sum_{\mathfrak{p}}
\beta_{\mathfrak{p}}(\mathcal{L}^{\otimes r^2}, \mathcal{F}, P) \log N\mathfrak{p} + \sum_{\sigma
\colon K \to \mathbb{C}} \beta_\sigma(\overline{\mathcal{L}}^{\otimes r^2}, \overline{\mathcal{F}},
P) \Bigr),$$

with $h_{\overline{\mathcal{L}}^{\otimes r^2}}(P) = [K : \mathbb{Q}]^{-1}
\widehat{\deg}(P^* \overline{\mathcal{L}}^{\otimes r^2})$ and the
[base-point multiplicities](base-point-multiplicities.md) $\beta_{\mathfrak{p}}$, $\beta_\sigma$,
where $h_2$ is the
[ℓ²-height](../../../../NumberTheory/heights-mahler-measure/l2-height-of-projective-points.md) and
$h_F^{\mathrm{Del}}(A) = h_F(A) + \frac{g}{2} \log \pi$, for the
[stable Faltings height](../../stable-faltings-height/faltings-height.md) $h_F$, is the stable
Faltings height in Deligne's normalization that Pazuki uses. For the zero section $P =
\varepsilon$, the left-hand side is $0$, as $\varepsilon^* \overline{\mathcal{L}}$ is trivial for
a cubist $\overline{\mathcal{L}}$, and $\Theta(0)$ defines the [theta height](../theta-height.md):
$h_2(\Theta(0)) = h_\Theta(A, L)$.

This is Pazuki's Lemma 5.2. He writes $\hat h_L(P)$ on the left-hand side, the Néron–Tate height,
and in the published version $\beta_\sigma(\overline{\mathcal{L}}, \overline{\mathcal{F}}, P)$ in
the last sum, where the arXiv version has $\overline{\mathcal{L}}^{\otimes r^2}$. The derivation he
gives yields the left-hand side above: for $P$ one of the sections $\varepsilon_x$ of the model, it
is $\hat h_{L^{\otimes r^2}}(P) = r^2 \hat h_L(P)$ by the
[Néron–Tate heights on Moret-Bailly models](../moret-bailly-models/neron-tate-heights-on-moret-bailly-models.md)
applied to the model with $\overline{\mathcal{L}}^{\otimes r^2}$. Only $P = \varepsilon$ enters the
proof of Pazuki's Theorem 1.1, where both readings give $0$.

Pazuki's proof: as $\overline{\mathcal{O}(1)}$ on $\mathbb{P}(\mathcal{F}) \cong
\mathbb{P}^{r^{2g} - 1}_{\mathcal{O}_K}$ is $\pi^* \pi_* \overline{\mathcal{L}} \otimes
\overline{\mathcal{O}(1)}$ for the standard metric, the $\ell^2$-height satisfies $h_2(Q) =
h_{\overline{\mathcal{F}}}(Q) - [K : \mathbb{Q}]^{-1} \widehat{\deg}(\pi_*
\overline{\mathcal{L}})$; here $\pi_* \overline{\mathcal{L}}$ has rank $\rho(L) = 1$, since $L$
defines a principal polarization, so the
[Arakelov slope](../moret-bailly-models/arakelov-slope-of-moret-bailly-models.md) gives $h_2(Q) =
h_{\overline{\mathcal{F}}}(Q) + \frac{1}{2} h_F^{\mathrm{Del}}(A) + \frac{g}{4} \log(2\pi)$, his
(16). The [height formula with base points](heights-of-integral-points-and-base-points.md), applied
to $(\mathcal{A}, \overline{\mathcal{L}}^{\otimes r^2}, \overline{\mathcal{F}})$, and the equality
of the morphism $i_K \colon \mathcal{A}_K \to \mathbb{P}(\mathcal{F}_K)$ with $\Theta$ give the
formula.

## Depends on

- [Isometric extension of the theta structure to a Moret-Bailly model](isometric-extension-of-the-theta-structure.md),
  for the setting and $\overline{\mathcal{F}}$
- [Base-point multiplicities of a hermitian linear system](base-point-multiplicities.md), for
  $h_{\overline{\mathcal{L}}^{\otimes r^2}}$, $\beta_{\mathfrak{p}}$ and $\beta_\sigma$
- [Theta structures of level r and theta embeddings](../theta-structure.md), for $\Theta$
- [ℓ²-height of a point of projective space](../../../../NumberTheory/heights-mahler-measure/l2-height-of-projective-points.md),
  for $h_2$
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $h_F$

## Proof depends on

- [Heights of integral points and base points](heights-of-integral-points-and-base-points.md), for
  the comparison of $h_{\overline{\mathcal{L}}^{\otimes r^2}}$ and $h_{\overline{\mathcal{F}}}$
- [Arakelov slope of a Moret-Bailly model](../moret-bailly-models/arakelov-slope-of-moret-bailly-models.md),
  for $\widehat{\deg}(\pi_* \overline{\mathcal{L}})$
- [Isometric extension of the theta structure to a Moret-Bailly model](isometric-extension-of-the-theta-structure.md),
  for the isometry $\overline{\mathcal{F}} \to \pi_* \overline{\mathcal{L}}^{\otimes r^2}$
- [Line bundles on abelian varieties](../../line-bundles-on-abelian-varieties.md), for $\rho(L) =
  h^0(A, L) = 1$ when $\varphi_L$ is an isomorphism
- [Theta height](../theta-height.md), for $h_2(\Theta(0)) = h_\Theta(A, L)$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: §5.1, p. 39, with equation (16), and Lemma 5.2, pp. 39–40;
  Theorem 3.4 (ii), p. 33, and Remark 3.5, p. 34; the numbering agrees with arXiv:0907.1458v2,
  whose Lemma 5.2 has $\overline{\mathcal{L}}^{\otimes r^2}$ in the archimedean terms.
