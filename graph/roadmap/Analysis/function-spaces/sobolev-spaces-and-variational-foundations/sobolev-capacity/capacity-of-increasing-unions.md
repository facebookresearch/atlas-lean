# Sobolev capacity of increasing unions

Fix $1<p<\infty$. If $E_1\subseteq E_2\subseteq\cdots$ are arbitrary subsets of $\mathbb R^n$, their inhomogeneous Sobolev capacities satisfy

$$
\operatorname{cap}_p\!\left(\bigcup_{j=1}^{\infty}E_j\right)
=\lim_{j\to\infty}\operatorname{cap}_p(E_j).
$$

The limit is in $[0,\infty]$; the sets need not be open, compact or measurable.

## Depends on

- [Inhomogeneous Sobolev capacity](inhomogeneous-sobolev-capacity.md): the variational capacity uses the full first-order energy on Euclidean space.

## Proof depends on

- [Sobolev capacity is an outer measure](sobolev-capacity-is-an-outer-measure.md): monotonicity gives the bound of the limiting capacities by the capacity of the union.
- [Bounded test functions for Sobolev capacity](bounded-test-functions-for-sobolev-capacity.md): take normalized near-minimizers and their running maxima; the maxima are admissible on the successive sets.
- [Completeness of Sobolev spaces on open domains](../completeness-of-sobolev-spaces-on-domains.md): for $1<p<\infty$, the bounded running maxima have a subsequence converging weakly in $W^{1,p}$. This gives weak convergence of the functions and their gradients along that subsequence, but does not by itself identify the limit with the pointwise supremum.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md) and [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): Alternative identification of the limit: write $0\le v_k\uparrow v$ for the running maxima. The uniform energy bound gives $\int v^p=\lim_k\int v_k^p<\infty$, and $|v-v_k|^p\le v^p$ gives convergence to $v$ in $L^p$. Thus the function component of the weak limit is $v$ almost everywhere.
- [Weak lower semicontinuity of the norm](../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md): apply lower semicontinuity separately to the $L^p$ norms of the functions and their Euclidean-vector weak gradients; this passes the full energy bound to the limit without changing the constant.

## Expansion

Attach the max/min energy identity (Remark 2.4(3), p. 31, and p. 96) and telescope the one-step inequality on p. 97, using the summation index $k$ in each difference and in $\varepsilon2^{-k}$.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.1, “Sobolev capacity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=98), Department of Mathematics, Aalto University, 2026, §4.1, Theorem 4.6 and proof, pp. 95–97. The proof uses the two-function gradient rules of Remark 2.4(3), p. 31, weak convergence from Theorem 2.24, p. 45, and weak lower semicontinuity (Lemma 2.11, p. 40). The sum on p. 97 is read with its running index; the strong-$L^p$ identification via monotone and dominated convergence is an alternative justification here.

## Related topics

- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): the corresponding continuity property of a measure is not a substitute for the capacity argument.
