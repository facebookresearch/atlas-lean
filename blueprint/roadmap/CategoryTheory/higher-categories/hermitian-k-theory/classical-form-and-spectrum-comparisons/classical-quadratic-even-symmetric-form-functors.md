# Classical quadratic, even and symmetric form functors

Let $(M,\sigma)$ be invertible over an associative ring $R$ and let $P$ be finite projective over $R$. Set $B(P)=\operatorname{Hom}_{R\otimes_{\mathbb Z}R}(P\otimes_{\mathbb Z}P,M)$ with transposition combined with $\sigma$. Write $N$ for the ordinary trace. Define the quadratic, even and symmetric functors by
$$Q_{\mathrm{proj}}^q(P)=B(P)_{C_2},\qquad Q_{\mathrm{proj}}^{\mathrm{ev}}(P)=\operatorname{im}\big(N\colon B(P)_{C_2}\to B(P)^{C_2}\big),\qquad Q_{\mathrm{proj}}^s(P)=B(P)^{C_2}.$$
Each is a reduced degree-two functor to abelian groups with cross effect $\operatorname{Hom}_{R\otimes_{\mathbb Z}R}(P\otimes_{\mathbb Z}P',M)$ at $(P,P')$.

## Construction

Expand the bilinear group for $P\oplus P'$ into four blocks. The two off-diagonal blocks are exchanged by transposition, so their coinvariants, invariants and trace image identify with the same mixed bilinear group. The diagonal blocks give the split decomposition; the mixed block is additive separately in $P,P'$.

## Depends on

- [Invertible ring modules with involution](invertible-ring-module-with-involution.md)
- [Reduced degree-two functors on projectives](reduced-degree-two-projective-polynomial-functor.md)
- [Bilinear forms on finite projective modules](projective-bilinear-eilenberg-maclane-comparison.md)

## Expansion

1. Compute the two mixed summands of the bilinear group of a direct sum, where transposition exchanges the summands. Compare their coinvariants, invariants and norm image to obtain the common cross effect, including the natural maps from quadratic to even to symmetric forms.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2 — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Definition 4.2.20 and Remark 4.2.21, p. 72.
