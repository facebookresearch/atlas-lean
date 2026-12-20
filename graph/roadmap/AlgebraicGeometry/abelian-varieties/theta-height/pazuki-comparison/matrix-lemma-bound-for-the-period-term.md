# Matrix lemma bound for the period term

Let $g \ge 1$ be an integer and $r \ge 2$ an even integer. Let $K$ be a number field, $A$ an
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over $K$, and $L$ an ample line bundle on
$A$ that is [symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md) and
defines a principal [polarization](../../rigidity-line-bundles-and-duality/polarization.md). For every embedding
$\sigma \colon K \to \mathbb{C}$ let $\tau_\sigma$ be a [period matrix](../period-matrices.md) of
$(A_\sigma, L_\sigma)$ in Siegel's fundamental domain $\mathfrak{F}_g$, and let $h_\Theta(A, L)$ be
the [theta height](../theta-height.md) of level $r$ of the base change of $(A, L)$ to
$\overline{\mathbb{Q}}$. Then

$$\frac{1}{[K : \mathbb{Q}]} \sum_{\sigma \colon K \to \mathbb{C}} \bigl| \log
\det(\operatorname{Im} \tau_\sigma) \bigr| \le C(g) \log \bigl( \max\{h_\Theta(A, L), 1\} + 2
\bigr), \qquad C(g) = \frac{8g}{\pi} \bigl( 1 + 2g^2 \log(4g) \bigr).$$

This is Pazuki's Remark 1.2: the existence of some constant $C(g)$ is the matrix lemma of Masser,
and Pazuki states that the article of David and Philippon, p. 697, and a few calculations give the
explicit constant $C(g)$ above.

## Expansion

This node is still to be broken down. A good expansion states and links:

- Masser's matrix lemma, for which Pazuki's Remark 1.2 cites D. W. Masser, *Small values of heights on
  families of abelian varieties*, in *Diophantine approximation and transcendence theory* (Bonn,
  1985), Lecture Notes in Math. 1290, Springer, 1987, 109–148, p. 115, and D. Masser and G. Wüstholz,
  *Periods and minimal abelian subvarieties*, Ann. of Math. 137 (1993), 407–458, p. 436;
- the explicit form, for which Pazuki's Remark 1.2 cites S. David and P. Philippon, *Minorations des
  hauteurs normalisées des sous-variétés de variétés abéliennes II*, Comment. Math. Helv. 77 (2002),
  639–700, p. 697, and the calculation that gives $C(g)$.

Pazuki's Remark 1.2 also points to a similar statement with the Faltings height in place of the theta
height, P. Graftieaux, *Formal groups and the isogeny theorem*, Duke Math. J. 106 (2001), 81–121,
Lemma 2.12, p. 99. [Autissier's matrix lemma](../../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/matrix-lemma.md)
is another form of the matrix lemma for the Faltings height: it bounds $\sum_\sigma
\rho(A_\sigma, L_\sigma)^{-2}$, with $\rho$ the least norm of a nonzero period, by the Faltings
height, and does not by itself bound the period term by the theta height.

## Depends on

- [Period matrices of principally polarized complex abelian varieties](../period-matrices.md), for
  $\tau_\sigma$
- [Theta height](../theta-height.md), for $h_\Theta(A, L)$
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for
  symmetric line bundles
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [C](../../../../Analysis/inequalities/constants-of-pazuki-s-theta-height-comparison/c.md), for $C(g)$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Remark 1.2, p. 21; the numbering agrees with
  arXiv:0907.1458v2. (not read; unverified)
