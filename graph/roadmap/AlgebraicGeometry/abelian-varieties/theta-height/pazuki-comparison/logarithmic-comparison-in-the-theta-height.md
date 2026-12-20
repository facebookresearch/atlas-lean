# Comparison of the theta height and the Faltings height with an error in the theta height

Let $g \ge 1$ be an integer, $r \ge 2$ an even integer, $K$ a number field, $A$ an
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over $K$ and $L$ an ample
[symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md) line bundle on
$A$ defining a principal [polarization](../../rigidity-line-bundles-and-duality/polarization.md). Let $h_\Theta(A, L)$ be the
[theta height](../theta-height.md) of level $r$ of the base change of $(A, L)$ to
$\overline{\mathbb{Q}}$, $h_F^{\mathrm{Del}}(A) = h_F(A) + \frac{g}{2} \log \pi$ for the
[stable Faltings height](../../stable-faltings-height/faltings-height.md) $h_F$, Pazuki's stable
Faltings height of Definition 2.1, with Deligne's metric (see
[his comparison of the two heights](../pazuki-height-comparison.md)), and

$$H_\Theta = \max\{h_\Theta(A, L), 1\}, \qquad H_F = \max\{h_F^{\mathrm{Del}}(A), 1\}.$$

Then, with $C_1(g, r) = 6 r^{2g} \log(r^{2g})$,

$$\Bigl| h_\Theta(A, L) - \frac{1}{2} h_F^{\mathrm{Del}}(A) \Bigr| \le C_1(g, r) \log(H_\Theta + 2)
\qquad \text{and} \qquad \Bigl| H_\Theta - \frac{1}{2} H_F \Bigr| \le C_1(g, r) \log(H_\Theta + 2).$$

The first inequality is Pazuki's Corollary 1.3 (1), and the second is its form in his Remark 1.5,
with $H_\Theta$ and $H_F$ in the left-hand side.

Pazuki obtains (1) from Theorem 1.1 (§5.2.1): by
[his comparison with the periods](theta-height-faltings-height-and-periods.md) and the
[matrix lemma bound](matrix-lemma-bound-for-the-period-term.md),

$$\Bigl| h_\Theta(A, L) - \frac{1}{2} h_F^{\mathrm{Del}}(A) \Bigr| \le \max\{|m(r, g)|, M(r, g)\} +
\frac{C(g)}{4} \log(H_\Theta + 2),$$

and $\log(H_\Theta + 2) \ge \log 3$. He gives no argument for Remark 1.5. Replacing $h_\Theta(A, L)$
by $H_\Theta$ changes the left-hand side by at most $1$, as $h_\Theta(A, L) \ge 0$; replacing
$h_F^{\mathrm{Del}}(A)$ by $H_F$ uses a lower bound for $h_F^{\mathrm{Del}}(A)$, such as
[Bost's lower bound](../../stable-faltings-height/bost-lower-bound.md) $h_F^{\mathrm{Del}}(A) \ge
-\frac{g}{2} \log(2\pi)$, which Pazuki quotes in his Remark 1.4.

## Depends on

- [Theta height](../theta-height.md), for $h_\Theta(A, L)$
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $h_F(A)$
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for
  symmetric line bundles
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [C₁](../../../../Analysis/inequalities/constants-of-pazuki-s-theta-height-comparison/c-2.md), for $C_1(g, r)$

## Proof depends on

- [Pazuki's comparison of the theta height, the Faltings height and the periods](theta-height-faltings-height-and-periods.md)
- [Matrix lemma bound for the period term](matrix-lemma-bound-for-the-period-term.md)
- [Bost's lower bound for the Faltings height](../../stable-faltings-height/bost-lower-bound.md), for
  the form with $H_F$
- [Theta height](../theta-height.md), for $h_\Theta(A, L) \ge 0$
- [Pazuki's constant $C_1(g, r)$](../../../../Analysis/inequalities/constants-of-pazuki-s-theta-height-comparison/first-comparison-constant-le.md), for the
  arithmetic of the constants in item (1) and Remark 1.5

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Corollary 1.3 (1), pp. 21–22, with $C_1(g, r)$ on p. 22;
  Remarks 1.4 and 1.5, p. 22; Definition 2.1, p. 26; the derivation from Theorem 1.1 in §5.2.1, p. 42; the numbering
  agrees with arXiv:0907.1458v2. (not read; unverified)
