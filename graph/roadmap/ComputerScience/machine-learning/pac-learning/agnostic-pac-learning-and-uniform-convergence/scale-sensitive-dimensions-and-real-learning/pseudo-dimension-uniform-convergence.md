# Uniform convergence for classes of finite pseudo-dimension

Classes of bounded functions with finite pseudo-dimension $d$ have covering numbers polynomial of degree $d$ in the inverse scale and hence obey uniform laws of large numbers at rate about $\sqrt{d \log n / n}$.

Let $F$ be a permissible class of measurable functions $f : Z \to [0, M]$ with $M > 0$. Its pseudo-dimension $\operatorname{Pdim}(F)$ is the VC dimension of the class of subgraph indicators $\{(z,t) \mapsto \mathbf{1}[f(z) > t] : f \in F\}$ on $Z \times \mathbb{R}$. For a probability measure $Q$ on $Z$ let $N(\varepsilon, F, L_1(Q))$ be the $\varepsilon$-covering number of $F$ in $L_1(Q)$.

**Theorem (Haussler; Pollard).** If $\operatorname{Pdim}(F) = d < \infty$, then for every probability measure $Q$ and every $\varepsilon \in (0, M]$,

$$
N(\varepsilon, F, L_1(Q)) \le e\,(d+1)\Big( \frac{2eM}{\varepsilon} \Big)^{d}.
$$

Consequently there is an absolute constant $c > 0$ such that for every distribution $P$ on $Z$, $n \ge 1$ and $\varepsilon \in (0, M]$,

$$
P^{n}\Big( \sup_{f \in F} \Big| \frac{1}{n}\sum_{i=1}^{n} f(Z_i) - \mathbb{E}_P f \Big| > \varepsilon \Big) \le 4e(d+1)\Big( \frac{32eM}{\varepsilon} \Big)^{d} \exp\Big( -\frac{c\,n\varepsilon^{2}}{M^{2}} \Big).
$$

In particular, for $\varepsilon \in (0, M]$ and $\delta \in (0,1)$, any measurable empirical risk minimizer over a loss class with values in $[0, M]$ and pseudo-dimension $d$ has excess risk at most $\varepsilon$ with probability at least $1 - \delta$ once

$$
n \ge \frac{4M^{2}}{c\,\varepsilon^{2}}\Big( d\log\frac{64eM}{\varepsilon} + \log\frac{4e(d+1)}{\delta} \Big),
$$

using the deviation bound at accuracy $\varepsilon/2$.

## Expansion

The covering bound is Haussler's sharpening of Pollard's packing argument: one bounds the size of an $\varepsilon$-separated set in $L_1(Q)$ by sampling points and thresholds at random and applying the Sauer-Shelah bound to the subgraph class, then uses a probabilistic packing lemma. The deviation bound follows by symmetrization with a ghost sample, conditioning on the double sample, covering in empirical $L_1$ at scale $\varepsilon/8$, and Hoeffding's inequality with a union bound. A good expansion adds pages for subgraph classes, $L_1(Q)$ packing versus covering, and the empirical-$L_1$ symmetrization lemma; the constants are those of the cited sources.

## Depends on

- [Empirical Covering Number](../../../generalization-bounds-and-concentration/rademacher-complexity/empirical-covering-number.md)
- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Haussler's sphere-packing bound for classes of bounded VC dimension](../../sample-complexity-and-combinatorial-dimensions/packing-and-one-inclusion-graphs/haussler-sphere-packing-bound.md)
- [Sauer bound for the growth function](../../sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)
- [Double-sample symmetrization: ghost samples and coordinate swaps](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/double-sample-symmetrization.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- David Haussler, *Decision theoretic generalizations of the PAC model for neural net and other learning applications*, Information and Computation 100(1) (1992), Theorem 6 and Section 4 (pseudo-dimension packing bound and uniform convergence). <https://doi.org/10.1016/0890-5401(92)90010-d>
- David Pollard, *Convergence of Stochastic Processes*, Springer Series in Statistics (1984), Chapter II, Section 4 (pseudo-dimension and uniform convergence). <https://doi.org/10.1007/978-1-4612-5254-2>
