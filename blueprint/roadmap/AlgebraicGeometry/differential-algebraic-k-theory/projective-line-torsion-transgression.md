# Projective-line transgression for an exact bundle sequence

Let $\mathcal V$ be a short exact sequence $0\to V_0\to V_1\to V_2\to 0$ of
flat complex vector bundles on a smooth manifold $M$, with Hermitian metrics
$h^{\mathcal V}=(h^{V_i})_{i=0}^2$. In Bunke–Tamme's deformation over
$Y=\mathbb P^1_{\mathbb C}$ the restrictions at $[0:1]$ and $[1:0]$ are,
respectively, $(V_1,h^{V_1})$ and $(V_0\oplus V_2,h^{V_0}\oplus h^{V_2})$,
with their flat connections. For a flat bundle over $M$, write $\omega(h^{V_i})$
for its characteristic form with that metric. The degree-$-1$ element
$U(\mathcal V,h^{\mathcal V})=\operatorname{II}(\omega(g^W))$ in
$\mathrm{DR}_{\mathrm{Mf},\mathbb C}^{-1}(M)$, defined by the signed
projective-line chain homotopy $\operatorname{II}$ of (136), satisfies

$$
-dU(\mathcal V,h^{\mathcal V})
=\omega(h^{V_0})-\omega(h^{V_1})+\omega(h^{V_2}).
$$

The form to compare with Bismut–Lott torsion is not $U$. Write
$Z=U+\alpha(h^{\mathcal V})$, with the alternating Chern–Simons correction
$\alpha$ of (157), and take
$T'_{2p-2}=\operatorname{Im}(\widetilde Z(p))$ for $p\geq 1$, with the
projection of (141). Then $T'=\sum_{p\geq 1}T'_{2p-2}$ agrees modulo exact
forms with the Bunke–Tamme-normalized Bismut–Lott form. If the sequence
splits as flat bundles and the middle metric is the orthogonal sum of the
outside metrics, then $U=0$ and $T'=0$.

## Proof sketch

In the orthogonal splitting of the underlying bundles, write the middle
connection as $\nabla^{V_0}\oplus\nabla^{V_2}+E$, with the off-diagonal
$E$ mapping $V_2$ to $V_0$. The deformation uses
$W=(\operatorname{pr}_M^*V_0\otimes\operatorname{pr}_Y^*\mathcal O(1))\oplus\operatorname{pr}_M^*V_2$
and the off-diagonal term $\operatorname{pr}_M^*E\otimes\operatorname{pr}_Y^*y$,
where $[x:y]$ are the homogeneous coordinates on $Y$. The metric interpolation
is equal to the induced middle metric near $[0:1]$ and to the split metric
near $[1:0]$. In (137), $f_0^*-f_1^*=d\operatorname{II}+\operatorname{II}d$;
apply this identity to the closed form $\omega(g^W)$ to obtain (156).
Equations (158)–(161) give the differential of the imaginary component of
$Z$ in the torsion characterization, and the construction is natural and
smooth. In the flat orthogonal split case, the $U(2)$-invariant characteristic
forms are harmonic in the $Y$-direction; $\operatorname{II}$ annihilates them
and the component $\widetilde\alpha$ also vanishes. This is the vanishing of
$T'$, not a claim that the entire corrected triple $Z$ vanishes. The torsion
characterization now gives (162).

## Depends on

- [The manifold/arithmetic logarithmic Hodge input](arithmetic-manifold-hodge-input.md)

## Proof depends on

- [Local good geometry for arithmetic K cycles](arithmetic-local-good-geometry.md)
- [Characterization of the Bismut–Lott exact-sequence torsion form](torsion-form-characterization.md)

## Sources

- U. Bunke and G. Tamme, [*Regulators and cycle maps in higher-dimensional differential algebraic K-theory*](https://doi.org/10.1016/j.aim.2015.08.004), *Advances in Mathematics* (2015); [author text, arXiv:1209.6451v5](https://arxiv.org/abs/1209.6451v5), §5.4.2, equations (136)–(137), projection (141), and §5.7.2, equations (154)–(165), especially (156), (159), and (162).
