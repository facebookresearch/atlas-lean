# Pazuki's comparison of the theta height, the Faltings height and the periods

Let $g \ge 1$ be an integer and $r \ge 2$ an even integer. Let $K$ be a number field, $A$ an
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over $K$, and $L$ an ample line bundle on
$A$ that is [symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md) and
defines a principal [polarization](../../rigidity-line-bundles-and-duality/polarization.md). Let $h_\Theta(A, L)$ be the
[theta height](../theta-height.md) of level $r$ of the base change of $(A, L)$ to
$\overline{\mathbb{Q}}$, and $h_F^{\mathrm{Del}}(A) = h_F(A) + \frac{g}{2} \log \pi$, where $h_F$ is
the [stable Faltings height](../../stable-faltings-height/faltings-height.md) in Faltings'
normalization, the stable Faltings height in Deligne's normalization that Pazuki uses (his
Definition 2.1; see [his comparison of the two heights](../pazuki-height-comparison.md)). For every
embedding $\sigma \colon K \to \mathbb{C}$ let $\tau_\sigma$ be a
[period matrix](../period-matrices.md) of $(A_\sigma, L_\sigma)$ in Siegel's fundamental domain
$\mathfrak{F}_g$ (the points of the Siegel upper half space satisfying Pazuki's conditions S. 1–S. 3,
§2.1, p. 25; see the period matrix page), so that $A_\sigma(\mathbb{C}) \cong \mathbb{C}^g /
(\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$ as principally polarized complex abelian varieties. Then

$$m(r, g) \le h_\Theta(A, L) - \frac{1}{2} h_F^{\mathrm{Del}}(A) - \frac{1}{4 [K : \mathbb{Q}]}
\sum_{\sigma \colon K \to \mathbb{C}} \log \det(\operatorname{Im} \tau_\sigma) \le M(r, g),$$

with

$$m(r, g) = g \Bigl[ \frac{1}{4} \log(4\pi) - \frac{1}{2} r^{2g} \log r \Bigr], \qquad M(r, g) =
\frac{g}{4} \log(4\pi) + g \log r + \frac{g}{2} \log \Bigl( 2 + \frac{2}{3^{1/4}} \, 2^{g^3/4}
\Bigr).$$

This is Pazuki's Theorem 1.1, which he states for $A$ over $\overline{\mathbb{Q}}$ and a number field
$K$ over which $A$ and $L$ are defined. The middle term does not depend on the choice of the
$\tau_\sigma$ nor on $K$: the period term is unchanged by a finite extension of $K$ (see the period
matrix page), and so is $h_F$.

Pazuki's proof (§5.2.1): enlarge $K$ to a number field over which there is a
[Moret-Bailly model](../moret-bailly-models/existence-of-moret-bailly-models.md) of $(A, L,
A_{r^2})$, the points of order dividing $r^2$ are rational and a good choice of the theta structure
is defined. Apply the [heights through the theta embedding](heights-through-the-theta-embedding.md)
to the zero section $P = \varepsilon$: the left-hand side is $0$ and $h_2(\Theta(0)) = h_\Theta(A,
L)$, so

$$h_\Theta(A, L) - \frac{1}{2} h_F^{\mathrm{Del}}(A) = \frac{g}{4} \log(2\pi) - \frac{1}{[K :
\mathbb{Q}]} \Bigl( \sum_{\mathfrak{p}} \beta_{\mathfrak{p}} \log N\mathfrak{p} + \sum_\sigma
\beta_\sigma \Bigr).$$

By the [finite contributions](finite-base-point-contributions.md), items 1 and 3 at $\varepsilon$,
the finite sum lies between $0$ and $[K : \mathbb{Q}] \frac{g}{2} r^{2g} \log r$ (item 2). By the
[archimedean contributions](archimedean-base-point-contributions.md) with $z = 0$, $-\beta_\sigma -
\frac{1}{4} \log \det(\operatorname{Im} \tau_\sigma)$ is the middle term of the
[bounds for the theta function](theta-function-bounds.md), which lies between $\frac{g}{4} \log 2$
and $\frac{1}{2} \log c(g) + \frac{g}{4} \log 2 + g \log r$ for $\tau_\sigma \in \mathfrak{F}_g$.
Adding up gives $m(r, g)$ and $M(r, g) = \frac{g}{4} \log(4\pi) + g \log r + \frac{1}{2} \log
c(g)$.

## Depends on

- [Theta height](../theta-height.md), for $h_\Theta(A, L)$
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $h_F(A)$
- [Period matrices of principally polarized complex abelian varieties](../period-matrices.md), for
  $\tau_\sigma$ and $\mathfrak{F}_g$
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for
  symmetric line bundles
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [M](../../../../Analysis/inequalities/constants-of-pazuki-s-theta-height-comparison/m.md), for $m(r, g)$
- [M](../../../../Analysis/inequalities/constants-of-pazuki-s-theta-height-comparison/m-2.md), for $M(r, g)$

## Proof depends on

- [Existence of Moret-Bailly models](../moret-bailly-models/existence-of-moret-bailly-models.md), for
  a model over a finite extension of $K$
- [The stable Faltings height is invariant under finite extension](../../stable-faltings-height/faltings-height-field-base-change.md),
  for the passage to that extension
- [Heights of integral points through the theta embedding](heights-through-the-theta-embedding.md),
  at the zero section
- [Contribution of the finite places at the base points](finite-base-point-contributions.md)
- [Contribution of the archimedean places at the base points](archimedean-base-point-contributions.md)
- [Bounds for the norm of the theta function](theta-function-bounds.md)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Theorem 1.1, p. 21; its proof in §5.2.1, p. 42, which gives
  $M(r, g)$ in the form $\frac{g}{4} \log(4\pi) + g \log r + \frac{1}{2} \log c(g)$ and $m(r, g) =
  \frac{g}{4} \log(4\pi) - \frac{g}{2} r^{2g} \log r$; Definition 2.1, p. 26, for his stable
  Faltings height with Deligne's metric; the numbering agrees with arXiv:0907.1458v2. (not read; unverified)
