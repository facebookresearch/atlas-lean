# Quasiuniformly convergent Sobolev subsequence

Let $1<p<\infty$ and let $(u_i)$ be a sequence of real continuous functions in $W^{1,p}(\mathbb R^n)$ that is Cauchy in the Sobolev norm. There are a subsequence $(u_{i_k})$, a set $N$ of $p$-capacity zero and a real-valued limit $v$ on $\mathbb R^n\setminus N$ such that $u_{i_k}(x)\to v(x)$ for every $x\notin N$. For each $\varepsilon>0$ one can choose an open $G\supseteq N$ with $\operatorname{cap}_p(G)<\varepsilon$ such that the **same subsequence** converges uniformly to $v$ on $\mathbb R^n\setminus G$.

Use the inhomogeneous Sobolev capacity: $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The gradient has Euclidean length and an empty infimum is $+\infty$.

## Depends on

- [Quasieverywhere with respect to Sobolev capacity](quasieverywhere-with-respect-to-sobolev-capacity.md): a capacity-zero set may be discarded.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the admissible functions are real first-order Sobolev functions on all of Euclidean space.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): the given terms themselves are continuous representatives.
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md): the sequence is Cauchy for the metric induced by the Sobolev norm.

## Proof depends on

- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): choose the subsequence, relabeled $v_i$, so that $\sum_i2^{ip}\|v_i-v_{i+1}\|_{W^{1,p}}^p<\infty$. Then $v_i$ and all its differences are measured in the norm given by the $p$th root of the full Sobolev energy. The sets $E_i=\{|v_i-v_{i+1}|>2^{-i}\}$ are open, and $2^i|v_i-v_{i+1}|$ is admissible on $E_i$. Its energy is $2^{ip}\|v_i-v_{i+1}\|_{W^{1,p}}^p$ by the absolute-value weak-gradient rule. Countable subadditivity of Sobolev capacity then bounds $\operatorname{cap}_p(G_j)$ for $G_j=\bigcup_{i\ge j}E_i$ by the tail of that summable series.
- [Monotonicity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md): $N=\bigcap_jG_j$ has capacity at most that of every $G_j$, hence zero; no continuity from above for general sets is needed.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): off $G_j$, the consecutive differences from index $j$ onward have absolute values at most $2^{-i}$, with tail sum $2^{1-m}$ from $i=m\ge j$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): the telescoping tails converge uniformly on each such complement by the summable bound. Completeness of the reals gives the same pointwise limit wherever at least one complement contains the point.
- [Sobolev capacity is an outer measure](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/sobolev-capacity-is-an-outer-measure.md)
- [Sobolev capacity bound for a dyadic increment set](sobolev-capacity-bound-for-a-dyadic-increment-set.md)

## Expansion


The outer-measure theorem supplies monotonicity and countable subadditivity, and the dyadic increment estimate supplies the bound for each open set before taking the tail union. Attach the absolute-value weak-gradient rule (§2.2, Theorem 2.3 and Remark 2.4(1)) that justifies computing the energy of the scaled absolute difference.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.3, “Quasicontinuity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=108), Department of Mathematics, Aalto University, 2026, Theorem 4.22, printed p. 105, with the open tail sets and geometric estimate in its proof on pp. 106–107. The capacity convention is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).

## Related topics

- [Egorov's theorem on the real line under integrable domination](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/egorov-s-theorem/exists-measure-lt-tendsto-uniformly-on-c.md): this Lebesgue-measure version on the line neither gives a Sobolev-capacity bound nor selects a subsequence from a Sobolev Cauchy sequence.
