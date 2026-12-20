# Number of near-optimal cells at a given depth

Let $(X_{h,i}, x_{h,i})$ be a [hierarchical partition](hierarchical-partition.md) of a set $\mathcal X$ with branching
factor $K$, let $\ell$ be a [semi-metric](semi-metric.md) on $\mathcal X$, let $f \colon \mathcal X \to \mathbb{R}$, and
let $f^*$ be the supremum in $\mathbb{R}$ of the values of $f$: their maximum when $f$ attains it, their least upper
bound when they are bounded above, and $0$ by convention when they are not. Let
$\delta \colon \mathbb{N} \to \mathbb{R}$, and let $\nu$, $d$ and $C$ be real numbers such that the cells are
[well shaped](well-shaped-cells.md) for $\ell$ and $\delta$ with constant $\nu$ and $d$ and $C$ satisfy the
[$\nu$-near-optimality condition up to $\delta(0)$](near-optimality-condition.md) for $f$. For a depth $h \ge 0$ with
$0 < \delta(h) \le \delta(0)$, let

$$
I_h = \{i : 0 \le i \le K^h - 1, \ f(x_{h,i}) + \delta(h) \ge f^*\}.
$$

Then

$$
|I_h| \le C \delta(h)^{-d},
$$

where the number of elements $|I_h|$ is compared as a real number and $\delta(h)^{-d}$ is a real power.

## Remarks

- In particular, the bound holds at every depth $h$ when $f$ attains its maximum, $\delta(h) > 0$ and
  $\delta(h + 1) \le \delta(h)$ for every $h$, which give $0 < \delta(h) \le \delta(0)$, and $\nu > 0$, $d \ge 0$ and
  $C > 0$.
- NeurIPS 2011, Lemma 1, states the bound under its Assumptions 1–4, with a decreasing sequence
  $\delta(h) > 0$ and $\nu > 0$, and for $d$ the near-optimality dimension of its Definition 1 and its constant $C$.
- The nodes $(h, i)$ with $i \in I_h$ are those whose [b-value](deterministic/b-value-of-a-node-for-doo.md)
  $f(x_{h,i}) + \delta(h)$ for [DOO](deterministic/doo.md) is at least $f^*$; the proof of the
  [loss of DOO](deterministic/loss-of-doo.md) shows that DOO expands only such nodes.

## Proof

Each cell contains its center, and a point lies in
[exactly one cell of each depth](each-point-lies-in-one-cell-of-each-depth.md), so the map $i \mapsto x_{h,i}$ is
injective on the finite set $I_h$; let $S$ be its image. For $i \in I_h$, $f(x_{h,i}) \ge f^* - \delta(h)$, so
$S \subseteq \mathcal X_{\delta(h)}$, the [set of $\delta(h)$-optimal points](epsilon-optimal-points.md). The
[open balls](open-ball-of-a-semi-metric.md) $B_\ell(x_{h,i}, \nu \delta(h))$, $i \in I_h$, are contained in the cells
$X_{h,i}$, as the cells are well shaped, and so are pairwise disjoint, as a point lies in one cell of depth $h$ only. As
$0 < \delta(h) \le \delta(0)$, the $\nu$-near-optimality condition with $\varepsilon = \delta(h)$ gives
$|S| \le C \delta(h)^{-d}$, and $|I_h| \le |S|$ as $i \mapsto x_{h,i}$ maps $I_h$ into $S$ and is injective on $I_h$.

## Sources

- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.3.1, Lemma 3.1 and its proof.
- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances
  in Neural Information Processing Systems 24 (NeurIPS 2011), Lemma 1.
