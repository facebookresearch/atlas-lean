# Contribution of the finite places at the base points

Let $A$, $L$, $r$, $K$, the [Moret-Bailly model](../moret-bailly-models/moret-bailly-model.md)
$(\pi \colon \mathcal{A} \to \operatorname{Spec} \mathcal{O}_K, i, \overline{\mathcal{L}}, \varphi,
(\varepsilon_x)_{x \in A_{r^2}})$ and $\overline{\mathcal{F}} = (\pi_*
\overline{\mathcal{L}})^{\Gamma} \subset \pi_* \mathcal{L}^{\otimes r^2}$ be as for the
[heights through the theta embedding](heights-through-the-theta-embedding.md), and let $P \in
\mathcal{A}(\mathcal{O}_K)$. With the [base-point multiplicities](base-point-multiplicities.md)
$\beta_{\mathfrak{p}}$:

1. for every nonzero prime ideal $\mathfrak{p}$ of $\mathcal{O}_K$,

    $$0 \le \beta_{\mathfrak{p}}(\mathcal{L}^{\otimes r^2}, \pi_* \mathcal{L}^{\otimes r^2}, P) \le
    \beta_{\mathfrak{p}}(\mathcal{L}^{\otimes r^2}, \mathcal{F}, P);$$

2. the differences satisfy

    $$\frac{1}{[K : \mathbb{Q}]} \sum_{\mathfrak{p}} \bigl( \beta_{\mathfrak{p}}(\mathcal{L}^{\otimes
    r^2}, \mathcal{F}, P) - \beta_{\mathfrak{p}}(\mathcal{L}^{\otimes r^2}, \pi_*
    \mathcal{L}^{\otimes r^2}, P) \bigr) \log N\mathfrak{p} \le \frac{g}{2} r^{2g} \log r;$$

3. if the component of the fibre $\mathcal{A}_{\mathbb{F}_{\mathfrak{p}}}$ containing
   $P_{\mathbb{F}_{\mathfrak{p}}}$ meets the closure in $\mathcal{A}$ of $\mathcal{A}_{K,
   r^2}(K)$, that is, if $x_{\mathbb{F}_{\mathfrak{p}}}$ and $P_{\mathbb{F}_{\mathfrak{p}}}$ lie in
   the same component for some $x \in \mathcal{A}(\mathcal{O}_K)_{r^2}$, then
   $\beta_{\mathfrak{p}}(\mathcal{L}^{\otimes r^2}, \pi_* \mathcal{L}^{\otimes r^2}, P) = 0$; in
   particular this holds for every $\mathfrak{p}$ when $P$ is the zero section $\varepsilon$.

Pazuki's proof: item 1 is the first inequality for
[nested linear systems](base-point-multiplicities-of-nested-linear-systems.md), applied to
$\mathcal{F} \subset \pi_* \mathcal{L}^{\otimes r^2}$. Item 2 is its second inequality, with
$\log \# (\pi_* \mathcal{L}^{\otimes r^2} / \mathcal{F}) = \widehat{\deg}(\pi_*
\overline{\mathcal{L}}^{\otimes r^2}) - \widehat{\deg}(\overline{\mathcal{F}})$, as $\mathcal{F}
\to \pi_* \overline{\mathcal{L}}^{\otimes r^2}$ is isometric with the same generic fibre, and

$$\widehat{\deg}(\pi_* \overline{\mathcal{L}}^{\otimes r^2}) - r^{2g} \widehat{\deg}(\pi_*
\overline{\mathcal{L}}) = [K : \mathbb{Q}] \, r^{2g} \Bigl( \frac{1}{4} \log \rho(L^{\otimes r^2}) -
\frac{1}{4} \log \rho(L) \Bigr) = [K : \mathbb{Q}] \, r^{2g} \, \frac{1}{4} \log(r^{2g})$$

by the [Arakelov slope](../moret-bailly-models/arakelov-slope-of-moret-bailly-models.md) of the
models with $\overline{\mathcal{L}}$ and with $\overline{\mathcal{L}}^{\otimes r^2}$, where
$\rho(L) = 1$ and $\rho(L^{\otimes r^2}) = r^{2g}$. Item 3 follows from the
[base points of Moret-Bailly models](../moret-bailly-models/base-points-of-moret-bailly-models.md)
with $n = r^2$.

## Depends on

- [Heights of integral points through the theta embedding](heights-through-the-theta-embedding.md),
  for the setting and $\overline{\mathcal{F}}$
- [Base-point multiplicities of a hermitian linear system](base-point-multiplicities.md), for the
  $\beta_{\mathfrak{p}}$

## Proof depends on

- [Base-point multiplicities of nested linear systems](base-point-multiplicities-of-nested-linear-systems.md),
  for items 1 and 2
- [Arakelov slope of a Moret-Bailly model](../moret-bailly-models/arakelov-slope-of-moret-bailly-models.md),
  for the index of $\mathcal{F}$ in $\pi_* \mathcal{L}^{\otimes r^2}$
- [Isometric extension of the theta structure to a Moret-Bailly model](theta-structure-extends-isometrically.md),
  for the isometry $\overline{\mathcal{F}} \to \pi_* \overline{\mathcal{L}}^{\otimes r^2}$
- [Base points of Moret-Bailly models](../moret-bailly-models/base-points-of-moret-bailly-models.md),
  for item 3
- [Moret-Bailly models and MB number fields](../moret-bailly-models/moret-bailly-model.md), for the
  model with $\overline{\mathcal{L}}^{\otimes r^2}$ (Remark 3.5)
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for $\rho(L) = 1$
  and $\rho(L^{\otimes r^2}) = r^{2g}$ by Riemann–Roch

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Proposition 5.3, p. 40, with its proof and footnote (3),
  p. 40; the numbering agrees with arXiv:0907.1458v2. (not read; unverified)
