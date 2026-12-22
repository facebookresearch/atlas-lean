# The Néron–Tate height and the normalized theta function at a point

Let $k$ be a number field and $A$ an
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over $k$ with a principal [polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$, which has a
[symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md) representative
over $k$; fix one, an invertible sheaf also written $L$, and let $E$ be the effective divisor of $A$
associated with it. For each embedding $\sigma \colon k \hookrightarrow \mathbb{C}$, let $\tau_\sigma$
be the point of Siegel's fundamental domain with $(A_\sigma, L_\sigma)$ isomorphic to $\mathbb{C}^g /
(\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$
([reduced period matrix](reduced-period-matrix-of-a-principal-polarization.md)), $y_\sigma =
\operatorname{Im} \tau_\sigma$, and

$$F_\sigma(\tau_\sigma p + q) = \det(2 y_\sigma)^{1/4} \sum_{n \in \mathbb{Z}^g} \exp\bigl(i \pi\,
{}^t(n + p)\, \tau_\sigma (n + p) + 2 i \pi\, {}^t n q\bigr) \qquad (p, q \in \mathbb{R}^g).$$

Let $(H_\sigma, \chi_\sigma)$ be the Appell–Humbert data on $\mathbb{C}^g / (\mathbb{Z}^g +
\tau_\sigma \mathbb{Z}^g)$ given by $H_\sigma(z, z') = {}^t \bar z\, y_\sigma^{-1} z'$ and
$\chi_\sigma(\tau_\sigma m + n) = (-1)^{{}^t m n}$ ($z, z' \in \mathbb{C}^g$, $m, n \in
\mathbb{Z}^g$). Identify $A_\sigma$ with $\mathbb{C}^g / (\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$,
so that the tangent space $t_{A_\sigma}$ is $\mathbb{C}^g$. The page assumes that, for each
embedding, the chosen identification carries the fixed symmetric representative to the sheaf of data
$(H_\sigma, \chi_\sigma)$; this is the identification Gaudron and Rémond fix. Let $h(A) = h_F(A) +
\frac{g}{2} \log \pi$, with $h_F$ the
[stable Faltings height](../../stable-faltings-height/faltings-height.md), and $a = -\bigl(h(A) +
\frac{g}{2} \log (2\pi)\bigr) / 2$.

Let $K$ be a finite extension of $k$ and $x \in A(K)$ a point not in the support of $E$, with
[Néron–Tate height](../../abelian-arithmetic-heights/neron-tate-height.md)
$\hat h_L(x)$ relative to $L$. For each embedding $\sigma \colon K \hookrightarrow \mathbb{C}$ let
$z_\sigma \in \mathbb{C}^g$ be a logarithm of $x$, $x = \exp_{A_\sigma}(z_\sigma)$, where
$A_\sigma$, $F_\sigma$ and the identification are those of the restriction of $\sigma$ to $k$. Then

$$a \le \hat h_L(x) + \frac{1}{[K : \mathbb{Q}]} \sum_{\sigma \colon K \hookrightarrow \mathbb{C}}
\log \lvert F_\sigma(z_\sigma) \rvert.$$

This is Lemme 8.3 of Gaudron and Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
the key step of their proof of [Bost's bound by integrals of theta
functions](bost-bound-by-theta-integrals.md).

## Expansion

This node is still to be broken down. A good expansion states and links, following the proof of
Gaudron and Rémond (p. 36) and their §6.1 (pp. 16–17):

- a Moret-Bailly model $(\mathcal{A}, \overline{\mathcal{L}}, \epsilon_x)$ of $(A, L, x)$ over a
  finite extension $K'$ of $K$: a smooth group scheme $\mathcal{A} \to \operatorname{Spec}
  \mathcal{O}_{K'}$ with generic fibre $A_{K'}$, a cubist hermitian invertible sheaf
  $\overline{\mathcal{L}}$ on $\mathcal{A}$ with generic fibre $L_{K'}$, and a section $\epsilon_x$
  lifting $x$;
- the adelic hermitian bundle $\overline{H}$ on $H = H^0(A_{K'}, L_{K'})$ that the model gives: the
  integral structure $H^0(\mathcal{A}, \mathcal{L})$ at the finite places (§6.1 (1)) and the $L^2$
  norms of the cubist metrics for the normalized Haar measures at the complex places;
- since $h^0(A, L) = 1$ and a nonzero $s \in H$ does not vanish at $x$, the formula
  $\hat\mu(\overline{H}) = \hat\mu(\epsilon_x^* \overline{\mathcal{L}}) + \frac{1}{[K' : \mathbb{Q}]}
  \sum_v [K'_v : \mathbb{Q}_v] \log \bigl( \lVert s(x) \rVert_{\epsilon_x^* \mathcal{L}, v} /
  \lVert s \rVert_{\overline{H}, v} \bigr)$, with $\hat\mu(\epsilon_x^* \overline{\mathcal{L}}) =
  \hat h_L(x)$ and $\hat\mu(\overline{H}) = a$ (§6.1 (2));
- the bound $\lVert s_v(\epsilon_x) \rVert_{\epsilon_x^* \mathcal{L}, v} \le 1$ at a finite place
  $v$, for $s_v$ a basis of $H^0(\mathcal{A}, \mathcal{L}) \otimes \mathcal{O}_v$;
- at a complex place, the theta function $\vartheta_\sigma$ of Lemme 8.2 (2), which under the
  identification above is a theta function associated with $L_\sigma$ (p. 35); the relation
  (§6.1 (3)) between the cubist norm and $\vartheta_\sigma$, with Lemme 8.2 (3), gives
  $\lVert s_\sigma(x) \rVert_{\epsilon_x^* \mathcal{L}, v} = \lvert F_\sigma(z_\sigma) \rvert$, and
  with Lemme 8.2 (1) gives $\lVert s_\sigma \rVert_{\overline{H}, v} = 1$.

## Depends on

- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $a$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for the
  symmetric representative of $L$
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [A reduced period matrix of a principally polarized complex abelian variety](reduced-period-matrix-of-a-principal-polarization.md),
  for the period matrices $\tau_\sigma$ and the logarithms $z_\sigma$
- [The Néron–Tate height of an abelian variety over a number field](../../abelian-arithmetic-heights/neron-tate-height.md),
  for $\hat h_L$

## Proof depends on

- [Moret-Bailly models and MB number fields](../../theta-height/moret-bailly-models/moret-bailly-model.md)
- [Existence of Moret-Bailly models](../../theta-height/moret-bailly-models/existence-of-moret-bailly-models.md)
- [Néron–Tate heights on Moret-Bailly models](../../theta-height/moret-bailly-models/neron-tate-heights-on-moret-bailly-models.md),
  for $\hat\mu(\epsilon_x^* \overline{\mathcal{L}}) = \hat h_L(x)$
- [Arakelov slope of a Moret-Bailly model](../../theta-height/moret-bailly-models/arakelov-slope-of-moret-bailly-models.md),
  for $\hat\mu(\overline{H}) = a$
- [Properties of the normalized theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/normalized-theta-properties-of-mem-funda.md)
  (Lemme 8.2)
- [The `L²` normalization of `F_τ`](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/integral-norm-sq-normalized-theta.md)
  (Lemme 8.2 (1))

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; arXiv:1105.1230 version 1, the
  version read, <https://arxiv.org/abs/1105.1230v1>: §8, the function $F_\sigma$, the data
  $(H_\sigma, \chi_\sigma)$ and Lemme 8.2, p. 34; the choice of the symmetric representative and of
  the identification, with $L_\sigma$ corresponding to the sheaf of data $(H_\sigma, \chi_\sigma)$,
  and Lemme 8.3, p. 35, with its proof, p. 36; §6.1, the Moret-Bailly model, the adelic hermitian
  bundles $\overline{H}_n$ and the relations (1)–(3), pp. 16–17; the height $h(A)$, Définition 2.1
  and the relation $h_F(A) = h(A) - \frac{g}{2} \log \pi$, §2.3, pp. 6–7.
