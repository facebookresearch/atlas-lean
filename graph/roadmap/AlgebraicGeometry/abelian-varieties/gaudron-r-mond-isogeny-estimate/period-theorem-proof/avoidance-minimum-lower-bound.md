# Lower bound for an avoidance minimum

Let $A$ be a complex
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) with a
[polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$, $B \subsetneq A$ an abelian subvariety, $B^\perp$ its
[orthogonal abelian subvariety](orthogonal-abelian-subvariety.md) and $b$ the degree of the
addition isogeny $B \times B^\perp \to A$. Then

$$\frac{\rho(B^\perp, L)}{b} \le \delta(A, L, B), \qquad \text{and in particular} \qquad
\frac{\rho(A, L)}{(\deg_L B)^2} \le \delta(A, L, B),$$

where $\delta(A, L, B)$ is the [avoidance minimum](essential-minimum.md) of $B$, $\rho$ the
[injectivity diameter](../autissier-matrix-lemma-proof/injectivity-diameter-of-a-polarization.md)
and $\deg_L B = (L|_B^{\dim B})$.

This is Proposition 4.3 of Gaudron and Rémond. In their proof, for a period $\omega \notin t_B$
realizing the minimum, write $b \omega = \omega_1 + \omega_2$ with $\omega_1 \in \Omega_B$ and
$\omega_2 \in \Omega_{B^\perp}$; as $t_B$ and $t_{B^\perp}$ are orthogonal, $\delta(A, L, B) =
d_L(\omega, t_B) = \lVert \omega_2 \rVert_L / b$, and $\omega_2 \ne 0$, so $\lVert \omega_2
\rVert_L \ge \rho(B^\perp, L) \ge \rho(A, L)$. The second inequality follows from $b \le h^0(B,
L)^2 \le (\deg_L B)^2$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for complex
  abelian varieties
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Avoidance and essential minima](essential-minimum.md)
- [Orthogonal abelian subvariety and the addition isogeny](orthogonal-abelian-subvariety.md), for
  $B^\perp$ and $b$
- [The injectivity diameter of a polarized complex abelian variety](../autissier-matrix-lemma-proof/injectivity-diameter-of-a-polarization.md),
  for $\rho$
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for the degree
  $(L|_B^{\dim B})$

## Proof depends on

- [Orthogonal abelian subvariety and the addition isogeny](orthogonal-abelian-subvariety.md), for
  $b \omega = \omega_1 + \omega_2$, the orthogonality of $t_B$ and $t_{B^\perp}$, and $b \le
  h^0(B, L)^2$
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for $h^0(B, L) =
  \deg_L B / (\dim B)! \le \deg_L B$ (Riemann–Roch)

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Proposition 4.3 and its proof, p. 12.
