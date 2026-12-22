# The degree ratio of a polarized abelian variety

Let $A$ be a complex
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ with a [polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$. For an
[abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md) $B$ of $A$ let $\deg_L B$ be its
degree for $L$, the self-intersection number $(L|_B^{\dim B})$ of the restriction of $L$ to $B$
(the number $(D^{\dim B})$ of Riemann–Roch in [line bundles on abelian
varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), item 2, for $L|_B = \mathcal{O}(D)$), a
positive integer as $L|_B$ is ample. For $B$ of codimension $t \ge 1$ put

$$x(B) = \Bigl(\frac{\deg_L B}{\deg_L A}\Bigr)^{1/t}.$$

For a polarized abelian variety $(A, L)$ over a number field $k$ and an embedding $\sigma \colon k
\hookrightarrow \mathbb{C}$, with $A_\sigma$ obtained by
[extension of scalars](../../stable-faltings-height/field-base-change.md), the **degree ratio** of
$(A, L)$ is

$$x = \min \{ x(B) : B \subsetneq A_\sigma \text{ an abelian subvariety} \},$$

which, as Gaudron and Rémond note, does not depend on $\sigma$ but only on $(A, L)$. It satisfies

$$(\deg_L A)^{-1} \le x \le (\deg_L A)^{-1/g},$$

the lower bound from $\deg_{L_\sigma} B \ge 1$ and the upper bound from $x \le x(\{0\})$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Quotient of an abelian variety by an abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for abelian subvarieties
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for the
  intersection numbers $(D^{\dim B})$
- [Base change of an abelian variety along a field extension](../../stable-faltings-height/field-base-change.md),
  for $A_\sigma$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  $\deg_L A$, §2.1, p. 6; $x(B)$, §4.1, p. 12; $x$ and its bounds, §4.2, p. 13.
