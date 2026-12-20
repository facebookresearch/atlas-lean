# Gaudron–Rémond period theorem

Let $k$ be a number field and $A$ an
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over $k$, with a [polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$, the class in the Néron–Severi
group of an ample invertible sheaf on $A$, and let $\deg_L A = (L^g)$ be the degree of $A$ for $L$.
For an embedding $\sigma \colon k \hookrightarrow \mathbb{C}$, let $A_\sigma$ be the complex abelian
variety obtained by [extension of scalars](../../stable-faltings-height/field-base-change.md),
$t_{A_\sigma}$ its tangent space at the origin, $\Omega_{A_\sigma} \subset t_{A_\sigma}$ its lattice
of periods, $\lVert \cdot \rVert_{L,\sigma}$ the hermitian norm on $t_{A_\sigma}$ given by the
[Riemann form](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md) of
$L_\sigma$, and $\delta(A_\sigma, L_\sigma)$ the [essential minimum](essential-minimum.md) of
$(A_\sigma, L_\sigma)$: the supremum, over the abelian subvarieties $B \ne A_\sigma$, of the
avoidance minimum $\delta(A_\sigma, L_\sigma, B) = \min \{ d_L(\omega, t_B) : \omega \in
\Omega_{A_\sigma} \setminus \Omega_B \}$. Then

$$\frac{1}{[k : \mathbb{Q}]} \sum_{\sigma \colon k \hookrightarrow \mathbb{C}} \frac{(\deg_L
A)^{1/g}}{\delta(A_\sigma, L_\sigma)^2} \le 50\, g^{2g+6} \max\bigl(1, h_F(A), \log \deg_L A\bigr),$$

where $h_F(A)$ is the [stable Faltings height](../../stable-faltings-height/faltings-height.md) of
$A$.

This is Théorème 1.2 of Gaudron and Rémond. They state it for two variants of the minimum: the
essential minimum above, which is always finite, and the least norm $\delta_0(A_\sigma, L_\sigma)$
of a period lying in the lattice of periods of no abelian subvariety $B \ne A_\sigma$ ($+\infty$
when there is none). As $\delta(A_\sigma, L_\sigma) \le \delta_0(A_\sigma, L_\sigma)$, the form
above implies the other.

For $B = \{0\}$ the avoidance minimum is the injectivity diameter $\rho(A_\sigma, L_\sigma)$, the
least norm of a nonzero period, so $\rho(A_\sigma, L_\sigma) \le \delta(A_\sigma, L_\sigma)$. The
matrix lemma bounds the mean of the $\rho(A_\sigma, L_\sigma)^{-2}$ with no factor $(\deg_L
A)^{1/g}$: [Autissier's lower bound for the height by the injectivity
diameters](../autissier-matrix-lemma-proof/height-lower-bound-by-injectivity-diameters.md), which
Gaudron and Rémond restate as their Théorème 3.1, gives the [matrix lemma for polarized abelian
varieties](matrix-lemma-for-polarized-abelian-varieties.md). The period theorem is the sharper
statement whose bound decreases as the degree grows.

Gaudron and Rémond derive from Masser and Wüstholz's *Periods and minimal abelian subvarieties* the
form: for a period $\omega$ of $A_\sigma$ and the smallest abelian subvariety $A_\omega$ whose
tangent space contains $\omega$, $\deg_L A_\omega \le c \max(1, h_F(A), \lVert \omega
\rVert^2_{L,\sigma})^\kappa$, with $c$ depending on $g$, $[k : \mathbb{Q}]$ and $\deg_L A$, and
$\kappa$ on $g$. Théorème 1.2 reads such a statement as a lower bound for the norms of the periods
of $A$ that are periods of no strict abelian subvariety. In the isogeny estimate it is applied to
an [abelian subvariety of a product of principally polarized abelian
varieties](../abelian-subvariety-from-the-period-theorem.md), keeping only the term of one
embedding; that page gives the source of this application.

The proof (§6.10.1, p. 25) starts from the [mean of the essential
minima](mean-of-the-essential-minima.md),

$$\frac{1}{[k : \mathbb{Q}]} \sum_{\sigma} \delta(A_\sigma, L_\sigma)^{-2} \le 23\, g^{2g+6}\, x
\max\bigl(1, h(A), \log \deg_L A\bigr),$$

with $h(A) = h_F(A) + \frac{g}{2} \log \pi$ and $x$ the [degree ratio](degree-ratio.md) of $(A,
L)$. By Riemann–Roch ([line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md),
item 2, with item 3 for $\chi(L) = h^0(A, L)$), $\deg_L A = g!\, h^0(A, L) \ge g!$, and the
[estimate](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/le-two-mul-max-log-factorial-and-log-pi.md) $g \le 2 \max(1, \log g!)$ gives $\frac{g}{2} \le \max(1, \log
\deg_L A)$, hence $h(A) \le \log(\pi e) \max(1, h_F(A), \log \deg_L A)$. As $23 \log(\pi e) \le 50$
and $x \le (\deg_L A)^{-1/g}$, the theorem follows.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Base change of an abelian variety along a field extension](../../stable-faltings-height/field-base-change.md),
  for $A_\sigma$
- [The exponential and the lattice of periods of a complex abelian variety](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md),
  for $\Omega_{A_\sigma}$
- [The Riemann form of an invertible sheaf on a complex abelian variety](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for the Riemann form of $L_\sigma$
- [The Riemann form is positive definite exactly for ample sheaves](../autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md),
  for $\lVert \cdot \rVert_{L,\sigma}$
- [Avoidance and essential minima](essential-minimum.md)
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md)

## Proof depends on

- [Mean of the inverse squares of the essential minima](mean-of-the-essential-minima.md)
  (Corollaire 4.6)
- [The degree ratio of a polarized abelian variety](degree-ratio.md), for $x \le (\deg_L A)^{-1/g}$
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for $\deg_L A =
  g!\, h^0(A, L)$
- [Two numerical estimates for the period theorem](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/le-two-mul-max-log-factorial-and-log-pi.md)

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>: the
  theorem of Masser and Wüstholz as they state it, p. 2; Théorème 1.2 with the
  two variants $\delta_0$ and $\delta$, p. 3; §2.3, the height $h(A)$, pp. 6–7; the proof of
  Théorème 1.2, §6.10.1, p. 25.
