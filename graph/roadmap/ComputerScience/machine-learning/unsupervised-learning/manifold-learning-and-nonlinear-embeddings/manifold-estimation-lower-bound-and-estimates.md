# Lower bound and geometric estimates for manifold estimation

Let $M$ range over the manifolds in $\mathcal M(\kappa)$ contained in a
fixed compact $K\subseteq\mathbb R^D$, with $d<D$ and $0<\sigma<\kappa$.
The sample consists of independent draws from the perpendicular-noise
law $Q_M$, and $R_n(\mathcal Q)$ is the minimax Hausdorff risk. This node
covers the lower bound on $R_n(\mathcal Q)$ and the geometric estimates
behind both rate bounds.

Genovese et al., Theorem 1 (p. 1264), state that under (A1)–(A4) some
$C_1>0$ satisfies $R_n(\mathcal Q)\ge C_1 n^{-2/(2+d)}$ for all large $n$.
Their proof in §3.2 applies Le Cam's two-point method to a reference
manifold and a copy changed by a local bump of height $\gamma$ (§§3.1
and 7.2). It needs room in $K$ for both manifolds, and it takes the
uniform laws on the two tubes, which the second remark on p. 1270
distinguishes from the laws of (A3) when the reach is finite.

For the upper bound, the first half of the data gives a preliminary
manifold, and the second half is used in thin regions formed by its
normal discs, called slabs in §4.2.

## Expansion

- Specify when $K$ accommodates the pair in §7.2 for every sufficiently small bump height $\gamma>0$, with both manifolds in $\mathcal M(\kappa)$ and Hausdorff distance $\gamma$.
- Decide whether the $O(\gamma^{(d+2)/2})$ bound of Theorem 6 on the integral of the absolute difference of the two observation densities holds for the laws of (A3). Section 7.2 bounds only the volume of the symmetric difference of the two tubes, while the densities of (A3) also vary inside the tubes (proof of Lemma 4). If it fails, find a pair that gives the rate or record the lower bound as open for this model.
- From such a pair, derive the rate $n^{-2/(2+d)}$ with Le Cam's two-point bound and the product-law affinity bound, equation (2), as in §3.2.
- Establish the Hellinger bracketing estimates and the pilot Hausdorff guarantee for the modified sieve maximum likelihood estimator in §§4.1–4.8.
- Establish the slab covering, conditional likelihood estimates and conversion from Hellinger error to local Hausdorff error in §§4.9–4.16.
- Check that the union of the local estimates in §4.17 is a measurable function of the sample, and control the probability of a large error on any slab.

## Depends on

- [Manifolds with a lower bound on reach](manifolds-with-a-lower-bound-on-reach.md)
- [Sampling a manifold with perpendicular noise](perpendicular-noise-sampling.md)
- [Extended Hausdorff distance](../../../../Topology/metric-spaces/hausdorff-distance-between-sets/extended-distance.md)
- [Minimax Hausdorff risk for manifold estimation](manifold-hausdorff-risk.md)
- [Hellinger distance](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist.md) (multiplied by $\sqrt{2}$ in §1.2)

## Proof depends on

- [Le Cam's two-point lower bound for one deterministic estimator](../../../../Probability/statistical-estimation/minimax-lower-bounds/mul-one-sub-total-variation-dist-le-two.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)
- The product-law affinity bound of Genovese et al., equation (2), with affinity given by the integral of the smaller of the two densities.
- The sieve likelihood bound for Hellinger brackets in §4.1 and the reach estimates in §2.1, Lemma 3.
- [Bernstein's inequality](../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md) (slab counts in Lemma 19)

## Sources

- C. R. Genovese, M. Perone-Pacifico, I. Verdinelli and L. Wasserman,
  [*Minimax Manifold Estimation*](https://jmlr.org/papers/volume13/genovese12a/genovese12a.pdf),
  Journal of Machine Learning Research 13 (2012), Theorems 1 and 2,
  p. 1264; §1.2, equation (2), p. 1265; §§2.1–2.2, pp. 1266–1270,
  especially Lemmas 3 and 4 and the second remark on p. 1270; §3,
  Lemma 5, Theorem 6 and the proof of Theorem 1, pp. 1270–1272;
  §§4.1–4.17, pp. 1272–1285; §§7.1–7.2, pp. 1287–1290.
