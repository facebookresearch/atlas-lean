# Individual fairness: maximal bias and the linear-programming formulation

For a finite set $V$ of individuals with a metric $d$ and a finite set $A$ of outcomes, a randomized classifier $M : V \to \Delta(A)$ is
Lipschitz when the total variation distance between $M(x)$ and $M(y)$ is at most $d(x, y)$, and the bias between distributions $S$ and $T$ on
$V$ is the largest statistical-parity difference $\mu_S(0) - \mu_T(0)$ over Lipschitz classifiers with outcomes $\{0, 1\}$ (Dwork et al.,
Definition 3.2). The Lipschitz condition, the earthmover distance, and the bound for one fixed classifier on a finite outcome set that is
Lipschitz for $d$, whose outcome distributions on $S$ and $T$ are at most the $d$-earthmover distance between $S$ and $T$ apart in total
variation distance, are stated on separate pages, listed under the dependencies. This node collects the clauses of Dwork et al. about the bias itself and the two linear-programming formulations.

The four items are:

1. The earthmover upper bound on maximal bias.
2. Equality for pseudometrics bounded by one.
3. The linear program for total variation distance.
4. The linear program for relative $\ell_\infty$ distance.

## Depends on


- [Individual fairness as a Lipschitz condition](is-lipschitz-fair.md)
- [Earthmover value](../../../../MeasureTheory/optimal-transport/finite-transport/earthmover.md)
- [Linear program](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md), for items 3 and 4
- [Maximal statistical-parity bias](maximal-bias.md)
- [Relative ℓ∞ distance between finite probability laws](../../distribution-shift-and-robustness/relative-linf-distance.md)
- [Lipschitz classifiers for relative ℓ∞ distance](../../distribution-shift-and-robustness/relative-linf-lipschitz-classifier.md)

## Proof depends on


- [Classifier-level earthmover bound](tv-dist-vec-mul-le-earthmover.md), for item 1
- [Strong linear programming duality](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md), for item 2
- [Earthmover distance as a minimum-cost flow](../../../../MeasureTheory/optimal-transport/wasserstein-distances/earthmover-by-flows-with-prescribed-net-outflow.md) (Lemma 3.2 of Dwork et al.), for item 2
- [The maximal bias is at most the earthmover distance](maximal-bias-le-earthmover.md)
- [The earthmover distance is at most the maximal bias for pseudometrics bounded by `1`](earthmover-le-maximal-bias.md)
- [The maximal bias equals the earthmover distance for pseudometrics bounded by `1`](maximal-bias-eq-earthmover.md)
- [Polynomial-size linear programming under total-variation Lipschitz constraints](../../distribution-shift-and-robustness/total-variation-fairness-linear-program.md)
- [Linear programming under relative ℓ∞ Lipschitz constraints](../../distribution-shift-and-robustness/relative-linf-fairness-linear-program.md)

## Sources

- Fairness Through Awareness — Dwork, Hardt, Pitassi, Reingold, Zemel, ITCS 2012, Definition 2.1, equation (6), Lemmas 2.1, 2.2 and 3.2, Definitions 3.2–3.3, and Theorem 3.3 with its proof. <https://www.cs.toronto.edu/~zemel/documents/fairAwareItcs2012.pdf>
