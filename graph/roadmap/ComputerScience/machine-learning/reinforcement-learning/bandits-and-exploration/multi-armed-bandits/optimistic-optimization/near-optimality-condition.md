# Near-optimality condition

Let $\ell$ be a [semi-metric](semi-metric.md) on a set $\mathcal X$, let $f \colon \mathcal X \to \mathbb{R}$, and let
$\mathcal X_\varepsilon$ be its [sets of ε-optimal points](epsilon-optimal-points.md). Let $\eta$ and $\varepsilon_0$ be
real numbers. Real numbers $d$ and $C$ satisfy the *$\eta$-near-optimality condition up to $\varepsilon_0$* for $f$ if,
for every $\varepsilon$ with $0 < \varepsilon \le \varepsilon_0$, every
[finite](../../../../../../SetTheory/finite-sets/finite-set.md) set $S \subseteq \mathcal X_\varepsilon$ whose
[open balls](open-ball-of-a-semi-metric.md) $B_\ell(x, \eta \varepsilon)$, $x \in S$, are pairwise disjoint has at most
$C \varepsilon^{-d}$ elements:

$$
\lvert S \rvert \le C \varepsilon^{-d},
$$

where $\varepsilon^{-d}$ is a real power and the number of elements $\lvert S \rvert$ is compared as a real number.

The sources take a function that attains its maximum, $\eta > 0$ (their $\nu$), $d \ge 0$ and $C > 0$. The 2011 paper
asks for the bound for every $\varepsilon > 0$, with no $\varepsilon_0$; the condition here, for
$0 < \varepsilon \le \varepsilon_0$, is the local one of the monograph's Remark 3.3, which asks for the bound only for
$\varepsilon \le \varepsilon_0$, for some $\varepsilon_0 \ge 0$. The monograph uses the local condition with its loss
bounds in Section 3.3.2, Example 2, and the proofs of the loss bounds use it only at
$\varepsilon = \delta(h) \le \delta(0)$. The sources also ask that the largest number of such disjoint balls be less
than $C \varepsilon^{-d}$; their use of the definition needs only "at most", which is taken here.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.2, Definition 1 (with $\eta = \nu$).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.3.1, Definition 3.1 and Remark 3.3, and Section 3.3.2, Example 2,
  which uses the local condition of Remark 3.3 with the loss bounds.
