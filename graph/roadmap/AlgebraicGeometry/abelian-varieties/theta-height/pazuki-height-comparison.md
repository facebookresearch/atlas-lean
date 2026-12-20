# Pazuki's comparison of the theta height and the Faltings height

Let $g \ge 1$ be an integer and $r \ge 2$ an even integer. Let $K$ be a number field, $A$ an
[abelian variety](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over $K$, and $L$ an ample line bundle on
$A$ that is [symmetric](../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md),
$[-1]^* L \cong L$, and defines a principal [polarization](../rigidity-line-bundles-and-duality/polarization.md): $\varphi_L \colon A
\to A^\vee$ is an isomorphism. Let $h_\Theta(A, L)$ be the [theta height](theta-height.md) of level
$r$ of the base change of $(A, L)$ to $\overline{\mathbb{Q}}$ along an embedding $K \to
\overline{\mathbb{Q}}$; it does not depend on the embedding, as Galois conjugation preserves the
$\ell^2$-height. Let $h_F(A)$ be the
[stable Faltings height](../stable-faltings-height/faltings-height.md) of $A$, in
Faltings' normalization. Pazuki's Definition 2.1 gives $\omega$ the metrics
$\|\alpha\|_\sigma^2 = \frac{i^{g^2}}{(2\pi)^g} \int_{A_\sigma(\mathbb{C})} \alpha \wedge
\bar\alpha$ of Deligne's normalization, with $(2\pi)^g$ in place of $2^g$, so his stable Faltings
height is

$$h_F^{\mathrm{Del}}(A) = h_F(A) + \frac{g}{2} \log \pi,$$

the height $h(A)$ of Gaudron and Rémond. Put

$$H_\Theta = \max\{h_\Theta(A, L), 1\}, \qquad H_F = \max\{h_F^{\mathrm{Del}}(A), 1\} =
\max\Bigl\{h_F(A) + \frac{g}{2} \log \pi, 1\Bigr\}.$$

Then

$$\Bigl| H_\Theta - \frac{1}{2} H_F \Bigr| \le C_2(g, r) \log \bigl( \min\{H_\Theta, H_F\} + 2
\bigr), \qquad C_2(g, r) = 1000 \, r^{2g} \bigl( \log (r^{2g}) \bigr)^5.$$

This is Pazuki's Corollary 1.3 (2), with both of its inequalities, $H_\Theta - \frac{1}{2} H_F \le
C_2(g, r) \log(\min\{H_\Theta, H_F\} + 2)$ and $\frac{1}{2} H_F - H_\Theta \le C_2(g, r)
\log(\min\{H_\Theta, H_F\} + 2)$, and with the explicit constant he gives. Pazuki states it for an
abelian variety over $\overline{\mathbb{Q}}$ with such a line bundle; every such pair is the base
change of one over a number field, and neither height changes under a finite extension of $K$
([invariance of the stable Faltings height](../stable-faltings-height/faltings-height-field-base-change.md)),
so the two statements agree. Item (1) of the corollary, with the form of Pazuki's Remark 1.5, is the
[comparison with an error in the theta height](pazuki-comparison/logarithmic-comparison-in-the-theta-height.md);
item (3), the comparison with the modified Faltings height of Pazuki's Definition 2.2, is not part
of this page.

Pazuki's proof (§5.2.1, pp. 42–43): item (2) follows from item (1) in the form of Remark 1.5,
$|H_\Theta - \frac{1}{2} H_F| \le C_1(g, r) \log(H_\Theta + 2)$ with $C_1(g, r) = 6 r^{2g}
\log(r^{2g})$, and Pazuki's Lemma 5.7, `Pazuki.abs_sub_le_mul_log_two_add_min`,
which bounds $|a - b|$ by $\tilde c \log(2 + \min\{a, b\})$ when $b \ge 1$ and $|a - b| \le c
\log(2 + a)$ with $c \ge 2$, where $\tilde c = c \log(6 + 2c \log(2c) - 2c) / \log 3$. Pazuki
leaves the choice of $a$ and $b$ implicit; the lemma needs
$b \ge 1$, which holds for $a = 2H_\Theta$, $b = H_F$ and $c = 2 C_1(g, r)$, and then $|H_\Theta -
\frac{1}{2} H_F| \le \frac{\tilde c}{2} \log(2 + 2\min\{H_\Theta, H_F\}) \le \frac{\tilde c}{2}
\bigl(1 + \frac{\log 2}{\log 3}\bigr) \log(\min\{H_\Theta, H_F\} + 2)$, a constant below
$C_2(g, r)$.

## Depends on

- [Theta height](theta-height.md), for $h_\Theta(A, L)$
- [Stable Faltings height](../stable-faltings-height/faltings-height.md), for
  $h_F(A)$
- [Is Symmetric](../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for
  symmetric line bundles
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Abelian scheme](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [C₂](../../../Analysis/inequalities/constants-of-pazuki-s-theta-height-comparison/c-3.md), for $C_2(g, r)$

## Proof depends on

- [Comparison of the theta height and the Faltings height with an error in the theta height](pazuki-comparison/logarithmic-comparison-in-the-theta-height.md),
  for item (1) in the form of Remark 1.5
- [Pazuki's constant $C_2(g, r)$](../../../Analysis/inequalities/constants-of-pazuki-s-theta-height-comparison/second-comparison-constant-le.md), for the
  constant below $C_2(g, r)$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Corollary 1.3, pp. 21–22; Definition 2.1, §2.2, p. 26 (the
  stable Faltings height, with the metric of Deligne's normalization); Definition 2.6, p. 30 (the
  theta height); the proof of Corollary 1.3 in §5.2.1, pp. 42–43, with Lemma 5.7. The numbering
  agrees with arXiv:0907.1458v2. (not read; unverified)
- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment.
  Math. Helv. 89 (2014), 343–403, §2.3, p. 352, <https://doi.org/10.4171/CMH/322>, for
  $h_F(A) = h(A) - \frac{g}{2} \log \pi$.
