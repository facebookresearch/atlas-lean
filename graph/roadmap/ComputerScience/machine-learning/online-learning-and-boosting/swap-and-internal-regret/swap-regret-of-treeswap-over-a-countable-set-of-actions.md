# Swap regret of TreeSwap over a countable set of actions

Let $\mathcal X$ be a countable set of actions, with the discrete σ-algebra, and let
$\mathcal F \subseteq [0,1]^{\mathcal X}$ be a class of utility functions that is closed under convex combinations: if
$f_1, f_2 \in \mathcal F$ and $\lambda \in [0,1]$, then $\lambda f_1 + (1 - \lambda) f_2 \in \mathcal F$. For a probability
distribution $x$ on $\mathcal X$ and $f \in \mathcal F$, write $f(x) = \sum_{s \in \mathcal X} x[s]\, f[s]$. For distributions
$x^{(1)}, \dots, x^{(T)}$ on $\mathcal X$ and utilities $f^{(1)}, \dots, f^{(T)} \in \mathcal F$, the normalized external and
swap regrets are

$$
\mathrm{ExtRegret} = \sup_{s^\star \in \mathcal X} \frac1T \sum_{t=1}^T \big(f^{(t)}[s^\star] - f^{(t)}(x^{(t)})\big),
\qquad
\mathrm{SwapRegret} = \sup_{\pi : \mathcal X \to \mathcal X} \frac1T \sum_{i \in \mathcal X} \sum_{t=1}^T x^{(t)}[i]\,
\big(f^{(t)}[\pi(i)] - f^{(t)}[i]\big).
$$

Suppose that for every horizon $n \ge 1$ there is a learner $\mathrm{Alg}$ that interacts with an adaptive adversary for
$n$ rounds, playing in each round a distribution $x^{(t)}$ on $\mathcal X$, then seeing the utility $f^{(t)} \in \mathcal F$
that the adversary chooses after observing $x^{(t)}$, and whose normalized external regret over these $n$ rounds is at
most $R_{\mathrm{Alg}}(n)$ against every such adversary.

Let $M \ge 2$ and $d \ge 1$ be integers and $T$ an integer with $M^{d-1} \le T \le M^d$. TreeSwap runs one instance of
$\mathrm{Alg}$ with horizon $M$ at each node of the $M$-ary tree of depth $d$, a node at depth $h \in \{1, \dots, d\}$ being a
sequence $\sigma_1, \dots, \sigma_{h-1}$ of digits in $\{0, \dots, M - 1\}$. In round $t \in \{1, \dots, T\}$, let
$\sigma_1, \dots, \sigma_d$ be the base-$M$ digits of $t - 1$. For each depth $h$ such that $h = d$ or
$\sigma_{h+1} = \dots = \sigma_d = 0$, the instance at the node $\sigma_1, \dots, \sigma_{h-1}$ is first updated, when
$\sigma_h > 0$, with the average of the utilities of the $M^{d-h}$ rounds before $t$, and then draws its next distribution.
TreeSwap plays $x^{(t)} = \frac1d \sum_{h=1}^d y_h^{(t)}$, where $y_h^{(t)}$ is the current distribution of the instance at
the node $\sigma_1, \dots, \sigma_{h-1}$, and then observes $f^{(t)}$.

Then for every sequence $f^{(1)}, \dots, f^{(T)} \in \mathcal F$ that an adversary chooses, each after observing the
distributions played so far,

$$
\mathrm{SwapRegret}\big(x^{(1:T)}, f^{(1:T)}\big) \le R_{\mathrm{Alg}}(M) + \frac{3}{d}.
$$

## Depends on

None.

## Proof depends on

None. The source writes the utility of TreeSwap as an average over the depths of the utilities of the instances along
the path, applies the external-regret bound of each instance to its block averages, and bounds the blocks that the
horizon $T$ cuts short (Section 3, the proof of Theorem 3.1, pp. 13–14).

## Remarks

The source's claims beyond the statement above. Dagan, Daskalakis, Fishelson and Golowich note that the bound does not
depend on the number of actions, which is what lets them apply it to infinite function classes (Section 3, p. 12, and
Section 3.2, p. 16). For a finite set of actions, losses in place of utilities, and a seeded learner with the inputs of
TreeSwap's construction in Lean, the pathwise bound is
[Swap regret of the path mixture is controlled by external regret of the levels](../fast-swap-regret-and-correlated-equilibria/treeswap-path-mixture-lemma.md).

## Sources

- Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0: an efficient reduction for large action spaces*, STOC 2024; the full version, arXiv:2310.19786v4 (the version read), with its printed page numbers: Section 2.1, the countable action set, the utilities and Definitions 2.1 and 2.2 (pp. 9–10), and Section 3, Assumption 1 and Theorem 3.1 (p. 12), Algorithm 1 (p. 13) and the proof of Theorem 3.1 (pp. 13–14). <https://arxiv.org/abs/2310.19786v4>
  - **The depth.** Theorem 3.1 takes $T, M, d \in \mathbb N$ with $M \ge 2$ and $M^{d-1} \le T \le M^d$; its bound $3/d$ needs $d \ge 1$, which the page states.
