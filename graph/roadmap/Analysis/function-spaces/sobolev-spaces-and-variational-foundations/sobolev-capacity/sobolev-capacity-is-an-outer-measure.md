# Sobolev capacity is an outer measure

For $1<p<\infty$, the inhomogeneous Sobolev $p$-capacity is an outer measure on $\mathbb R^n$. It assigns zero to $\varnothing$, satisfies $\operatorname{cap}_p(E)\le\operatorname{cap}_p(F)$ whenever $E\subseteq F$, and obeys

$$
\operatorname{cap}_p\!\left(\bigcup_{j=1}^{\infty}E_j\right)
\le\sum_{j=1}^{\infty}\operatorname{cap}_p(E_j)
$$

for every sequence of subsets of $\mathbb R^n$. Neither disjointness nor measurability is assumed.

## Depends on

- [Inhomogeneous Sobolev capacity](inhomogeneous-sobolev-capacity.md): the variational capacity uses the full first-order energy on Euclidean space.

## Proof depends on

- [Bounded test functions for Sobolev capacity](bounded-test-functions-for-sobolev-capacity.md): choose near-minimizing admissible functions between zero and one before forming their finite maxima.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): one may discard the countable union of the exceptional null sets on the admissibility neighbourhoods.
- [Completeness of Sobolev spaces on open domains](../completeness-of-sobolev-spaces-on-domains.md): for $1<p<\infty$, the bounded running maxima have a subsequence converging weakly in $W^{1,p}$. This gives weak convergence of the functions and their gradients along that subsequence, but does not by itself identify the limit with the pointwise supremum.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md) and [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): Alternative identification of the limit: write $0\le v_k\uparrow v$ for the running maxima. The uniform energy bound gives $\int v^p=\lim_k\int v_k^p<\infty$, and $|v-v_k|^p\le v^p$ gives convergence to $v$ in $L^p$. Thus the function component of the weak limit is $v$ almost everywhere. The same monotone convergence theorem integrates the increasing partial sums of the individual energy densities.
- [Weak lower semicontinuity of the norm](../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md): apply lower semicontinuity separately to the $L^p$ norms of the functions and their Euclidean-vector weak gradients; this passes the full energy bound to the limit without changing the constant.
- [Weak gradient bound for finite Sobolev maxima](weak-gradient-bound-for-finite-sobolev-maxima.md): the weak gradient of each running maximum is bounded almost everywhere by the largest gradient magnitude among its inputs, so its gradient energy is bounded by the sum of theirs.

## Expansion


The [weak gradient bound for finite Sobolev maxima](weak-gradient-bound-for-finite-sobolev-maxima.md) supplies the estimate for the running maxima. Attach the pointwise-limit criterion used directly in Kinnunen’s proof (§2.3, Theorem 2.24, pp. 45–46): when a bounded sequence in $W^{1,p}(\mathbb R^n)$, with $1<p<\infty$, converges almost everywhere to $v$, the limit belongs to $W^{1,p}(\mathbb R^n)$, and the functions and their weak gradients converge weakly to $v$ and $Dv$ in their respective $L^p$ spaces. This identifies the supremum as the Sobolev limit without the alternative strong-$L^p$ argument.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.1, “Sobolev capacity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97), Department of Mathematics, Aalto University, 2026, §4.1, Theorem 4.4 and proof, pp. 94–95. The author takes the pointwise supremum of the finite maxima and invokes weak compactness as in Theorem 2.24. The separate strong-$L^p$ identification of this supremum is an alternative justification here.
