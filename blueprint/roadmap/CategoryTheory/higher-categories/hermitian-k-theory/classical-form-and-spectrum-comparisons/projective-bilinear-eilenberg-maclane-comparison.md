# Bilinear forms on finite projective modules

Let $(M,\sigma)$ be a $\mathbb Z$-module with involution over an associative unital ring $R$, and let $P,Q$ be finite projective $R$-modules. The canonical map
$$H\operatorname{Hom}_{R\otimes_{\mathbb Z}R}(P\otimes_{\mathbb Z}Q,M)\longrightarrow\operatorname{hom}_{HR\otimes_{H\mathbb Z}HR}(HP\otimes_{H\mathbb Z}HQ,HM)=B_M(P,Q)$$
is an equivalence. It comes from the natural comparison $HP\otimes_{H\mathbb Z}HQ\to H(P\otimes_{\mathbb Z}Q)$ and Eilenberg–MacLane realization of module maps. In particular $B_M$ takes pairs of finite projectives to Eilenberg–MacLane spectra of abelian groups.

## Proof sketch

Both sides and the comparison preserve finite direct sums and retracts separately in $P$ and $Q$. When $P=Q=R$, the free-module tensor and function adjunction identifies the comparison with $\operatorname{id}_{HM}$.

## Depends on

- [Invertible ring modules with involution](invertible-ring-module-with-involution.md)
- [Perfect complexes over a ring](../../../../RingTheory/algebraic-k-theory/constructions/perfect-complexes-over-a-ring.md)

## Expansion

1. Identify the map (89) using the comparison from derived to ordinary tensor. Check the identity on the free pair, then pass to direct sums and projective retracts in each variable with the comparison natural in both inputs.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2 — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Lemma 4.2.3 with proof, p. 68.
