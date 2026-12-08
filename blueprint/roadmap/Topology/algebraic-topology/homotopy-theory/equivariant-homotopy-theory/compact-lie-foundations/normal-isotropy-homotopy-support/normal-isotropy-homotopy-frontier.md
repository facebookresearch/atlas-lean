# Normal-isotropy homotopy-group comparison

Let $G$ be a compact Lie group, $N$ a closed normal subgroup, and $U$ a
complete $G$-universe. Let $H$ be a closed subgroup containing $N$ and
$K=H/N\leq G/N$. Write $\mathcal F[N]$ for the family of closed subgroups
not containing $N$. Given a universal $\mathcal F[N]$-space $E\mathcal F[N]$,
let $\widetilde E\mathcal F[N]$ be the cofiber of the collapse map
$E\mathcal F[N]_+\to S^0$ to the non-basepoint. For a cofibrant orthogonal
$G$-spectrum $X$ in the Mandell–May model, the comparison
$$
\omega:\pi_*^H(X\wedge\widetilde E\mathcal F[N])
\longrightarrow\rho_*^K(X\wedge\widetilde E\mathcal F[N])
$$
is an isomorphism in every integer degree. For an orthogonal $G$-spectrum
$Y$, the group $\rho_q^K(Y)$ is $\pi_q^K(\operatorname{Fix}^N Y)$ of the
fixed diagram, indexed by the finite-dimensional $G$-subspaces $V\subset U$
with loop coordinates $V^N$ on $Y(V)^N$. The map $\omega$ takes $N$-fixed
points of representatives: an $H$-map $S^q\wedge S^V\to Y(V)$ for $q\geq0$
gives the $K$-map $S^q\wedge S^{V^N}\to Y(V)^N$. In degree $-q<0$, use
$V\supset\mathbb R^q$ for a fixed trivial $\mathbb R^q$ in $U$ and take
the orthogonal complements to it in $V$ and in $V^N$.

## Expansion

- Construct the fixed-diagram colimits, including the chosen trivial
  $\mathbb R^\infty$ and the containment convention for negative degrees.
- Establish the based $G$-CW level input for cofibrant $X$, including the
  compact-Lie triangulation used for the level cells, and the scalar smash
  comparison for the given universal-family cofiber. The construction of a
  universal-family space is a separate input.
- Apply the based mapping-class comparison at each representation level.
  Induce the source sphere from $H$ to $G$; because $G/H$ is $N$-fixed,
  its $N$-fixed source sphere bundle is induced from $K$ to $G/N$ with
  the fixed representation coordinates. Check compatibility with
  suspension and pass to the colimits in both degree conventions.
- Passing from the fixed diagram to a geometric fixed-point spectrum uses
  a separate prolongation by a CGWH coend and model comparison. Neither
  the Wirthmüller nor the Adams isomorphism is part of this comparison.

## Depends on

- [Normal-isotropy localization of space mapping classes](normal-isotropy-space-homotopy-comparison.md)
- [Universe-indexed equivariant homotopy groups](../level-and-homotopy-support/universe-indexed-equivariant-homotopy-groups.md)
- [The compact-Lie genuine-spectrum universe setting](../../equivariant-duality/compact-lie-spectrum-universe-setting.md)

## Sources

- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs AMS159 no755 (2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), V Definition 4.8(i),(iii),(v), p. 79, Notations 4.14, p. 81, and Lemma 4.16 and proof, pp. 81–82; III Definition 3.2, pp. 40–41, for the equivariant homotopy groups.
