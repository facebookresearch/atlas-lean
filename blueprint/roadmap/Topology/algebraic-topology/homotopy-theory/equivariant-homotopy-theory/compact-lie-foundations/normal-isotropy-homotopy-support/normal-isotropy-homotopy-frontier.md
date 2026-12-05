# Normal-isotropy homotopy-group comparison

Let $G$ be a compact Lie group, $N\trianglelefteq G$ closed, $U$ a complete $G$-universe, $H\le G$ closed with $N\subseteq H$, and $K=H/N\le G/N$. Let $X$ be a cofibrant orthogonal $G$-spectrum, let $E\mathcal F[N]$ be a universal $G$-CW space for the family of closed subgroups not containing $N$, and let $\widetilde E\mathcal F[N]$ be the based cofiber of $E\mathcal F[N]_+\to S^0$. With $Y=X\wedge\widetilde E\mathcal F[N]$, taking $N$-fixed points of representatives induces an isomorphism of graded groups

$$
\omega:\pi_*^H(Y)\xrightarrow{\;\cong\;}\rho_*^K(Y).
$$

For $q\ge0$, $\rho_q^K(Y)=\operatorname{colim}_{V\subset U}\pi_q((\Omega^{V^N}Y(V)^N)^K)$, with $V$ running over finite-dimensional $G$-subrepresentations. In degree $-r<0$, use $\pi_0$ and the indexing subspaces $V\supset\mathbb R^r$ of a fixed trivial copy of $\mathbb R^\infty\subset U$, with loop representation $V^N-\mathbb R^r$. Both colimits are over the $G$-subspaces $V$, not only the $N$-trivial subspaces. At a nonnegative stage the map takes the $N$-fixed points of $f:S^q\wedge S^V\to Y(V)$; in negative degree it uses $f:S^{V-\mathbb R^r}\to Y(V)$ in the same way.

## Expansion

- The fixed-diagram transition maps for the two representation-indexed $\rho$ colimits and their compatibility with restriction of maps to fixed points.
- Equivariant CW homotopy types of cofibrant spectrum levels for the compact-Lie model.
- The universal normal-family $G$-CW space and the levelwise scalar tensor with its collapse cofiber.
- For $q\ge0$, the fixed-map bijection for $A=(G/H)_+\wedge S^q\wedge S^V$ and $B=X(V)$; for degree $-r$, the same bijection with $A=(G/H)_+\wedge S^{V-\mathbb R^r}$. These bijections identify the stage maps because $G/H$ is $N$-trivial; use a $G$-CW homotopy model for $B$ as necessary.

## Depends on

- [Universe-indexed equivariant homotopy groups](../level-and-homotopy-support/universe-indexed-equivariant-homotopy-groups.md)
- [The compact-Lie genuine-spectrum universe setting](../../equivariant-duality/compact-lie-spectrum-universe-setting.md)
- [Spacewise normal fixed points form a diagram functor](../geometric-fixed-point-support/normal-thom-diagrams/normal-fixed-diagram-functor.md)
- [The family of subgroups not containing N](../geometric-fixed-point-support/scalar-tensor-and-isotropy/normal-excluded-isotropy-family.md)
- [The normal-isotropy collapse space](../geometric-fixed-point-support/scalar-tensor-and-isotropy/normal-isotropy-collapse-space.md)
- [Tensoring an orthogonal spectrum with a based space](../geometric-fixed-point-support/scalar-tensor-and-isotropy/scalar-space-tensor-orthogonal-spectrum.md)

## Proof depends on

- [Normal-isotropy localization of space mapping classes](normal-isotropy-space-homotopy-comparison.md)
- [An N-fixed orbit is a quotient-group orbit](normal-quotient-orbit-homeomorphism.md)

## Sources

- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the AMS 159, no. 755 (2002) — [published memoir](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), III Definition 3.2 and Theorem 4.2, pp. 40–41, 43; V Definition 4.8(i), (iii), (v), pp. 79–80; Notations 4.14 and Lemma 4.16 and proof, pp. 81–82.
