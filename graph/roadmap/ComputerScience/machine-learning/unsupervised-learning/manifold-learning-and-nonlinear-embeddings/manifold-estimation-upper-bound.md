# Upper bound for manifold estimation with perpendicular noise

Fix dimensions $d<D$, a compact set $K\subseteq\mathbb R^D$ and
$0<\sigma<\kappa$. Let $\mathcal M(\kappa)$ be the nonempty class of
admissible manifolds in $K$. For each $M$ in this class, take $n$
independent observations from its perpendicular-noise law $Q_M$.

There exist estimators $\widehat M_n$, each a measurable function of the
$n$ observations whose value is a subset of $K$, and a constant $C_2>0$
such that, for all sufficiently large $n$,

$$
\sup_{M\in\mathcal M(\kappa)}
\mathbb E_{Q_M^{\otimes n}}\!\left[H(\widehat M_n,M)\right]
\le C_2\left(\frac{\log n}{n}\right)^{2/(2+d)}.
$$

Here $H$ is the extended Hausdorff distance. The estimators may depend on
$d,D,K,\kappa$ and $\sigma$ but not on $M$. The constant and the sample
size threshold depend only on $d,D,K,\kappa,\sigma$ and are uniform over
$M$. Only $d$ occurs in the exponent. No condition that $K$ contain a
particular pair of manifolds is imposed. These estimators form a larger
class than the manifold-valued estimators in the minimax risk, so the
display is not a bound on $R_n(\mathcal Q)$.

## Expansion

- Repair the Hellinger bracketing of Lemma 11 (§4.5, pp. 1277–1278). Its
  proof takes $u_j-q=2\varepsilon^2/V(M_j\oplus(\sigma+\varepsilon^2))$
  at every point of the support $M\oplus\sigma$ of $q$, but at a point of
  $M\oplus\sigma$ outside $M_j\oplus\sigma$ the density $q_j$ is zero
  while $q$ is not, so $u_j\ge q$ is not shown there. The local
  bracketing on p. 1283 takes the same step. Give a bracketing with the
  stated entropy, or record the upper bound as open for this model.
- State the measurable codomain of the estimators: the space of subsets
  of $K$ they take values in and its σ-field. Then either align the
  estimator class with the manifold-valued class of the minimax risk or
  give a measurable reduction from one class to the other.

## Remarks

The source's claims beyond the statement above. Genovese et al.,
Theorem 2 (p. 1264), state the bound for an estimator with values in the
set of manifolds, as estimators are defined in §1; the estimator built in
§4.17 is the union of the slab estimates.

## Depends on

- [Manifolds with a lower bound on reach](manifolds-with-a-lower-bound-on-reach.md)
- [Sampling a manifold with perpendicular noise](perpendicular-noise-sampling.md)
- [Extended Hausdorff distance](../../../../Topology/metric-spaces/hausdorff-distance-between-sets/extended-distance.md)
- [Minimax Hausdorff risk for manifold estimation](manifold-hausdorff-risk.md)

## Proof depends on

- [Lower bound and geometric estimates for manifold estimation](manifold-estimation-lower-bound-and-estimates.md) (the pilot and slab estimates)
- [Hellinger distance](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist.md) (the paper uses $\sqrt{2}$ times this distance)
- The union bound over the slabs and bounded Hausdorff loss inside the fixed compact set, §4.17.

## Sources

- C. R. Genovese, M. Perone-Pacifico, I. Verdinelli and L. Wasserman,
  [*Minimax Manifold Estimation*](https://jmlr.org/papers/volume13/genovese12a/genovese12a.pdf),
  Journal of Machine Learning Research 13 (2012), Theorem 2, p. 1264;
  §1.2, pp. 1265–1266; §§2.1–2.2, especially (A1)–(A4) and the first
  remark on p. 1270; §6, item 4, p. 1287; §§4.1–4.2 and 4.12–4.17,
  pp. 1272–1274 and 1282–1285.
