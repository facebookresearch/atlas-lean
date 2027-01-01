# Planning lower bound under linear realizability of the optimal state values

In infinite-horizon total-cost planning with local simulator access, exact linear realizability of $v^\star$ with $d+1$ features of $2$-norm $O(1)$ and parameter norm $O(\sqrt d)$ does not prevent an exponential query cost: with $\Theta(d)$ actions, suboptimality at most $1/2$ needs $\Omega(2^{\min\{d, A/2\}}/d)$ queries per call.

**Setting.** A deterministic MDP has states $\mathcal{S}$, a nonempty finite action set, a successor $T(s,a)$ and a finite cost $c(s,a)\ge 0$. A policy's value is its expected undiscounted total reward, with reward $-c(s,a)$; $v^\star$ is the best value over policies. Equivalently, $-v^\star(s)$ is the infimum of total cost over infinite action sequences starting at $s$. A featurized MDP adds a state feature map $\varphi:\mathcal S\to\mathbb R^{d+1}$, and $v^\star$ is *linearly realizable* if $v^\star(s)=\langle\varphi(s),\theta^\star\rangle$ for every $s$. The *diameter* is the least number of actions sufficient to get from any state to any other state.

Access is *local*: the planner receives the initial state and its feature and may query only there or at states previously observed in simulated or executed transitions. Each transition reveals its cost, successor and successor feature. Simulated transitions do not move the real state or incur execution cost. The planner may know the action set, use a persistent random seed from any probability space, and remember the entire history across calls; its decisions for each fixed history are measurable in the seed. The *worst-case per-state query cost* is the largest number of simulator calls made in one call of the planner. The planner is called at every visited state. Its suboptimality $\delta$ is its expected total execution cost minus the optimal total cost at the fixed initial state $s_0=(0,\ldots,0)$; the planner's cost may be infinite.

**Theorem.** Fix an integer $d\ge 1$, a nonnegative integer $\beta_{\mathrm{sim}}$, and any such local planner with worst-case per-state query cost at most $\beta_{\mathrm{sim}}$. There is a deterministic featurized MDP on $\{-1,0,1\}^d$ with $A$ actions, where $A\le 2d+1$ and $A=\Theta(d)$, diameter $\Theta(d)$ and features of dimension $d+1$, such that $v^\star$ is exactly linearly realizable and takes values in $[-2,0]$, the feature vectors have $2$-norm $O(1)$, the parameter of $v^\star$ has $2$-norm $O(\sqrt d)$, and the policy the planner induces has suboptimality at $s_0$ satisfying

$$
\delta \ge \frac12 \left(\left\lfloor \frac{2^{(d-1)}}{d\,(\beta_{\mathrm{sim}}+1)} \right\rfloor - 1\right).
$$

In particular, $\delta\le 1/2$ forces $\beta_{\mathrm{sim}}=\Omega(2^{\min\{d,A/2\}}/d)$, where $A$ is the number of actions. The constants in these $O$, $\Theta$ and $\Omega$ bounds, and the threshold for the last bound, are independent of the dimension, budget and planner.

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Expansion

The MDPs share deterministic dynamics on $\{-1,0,1\}^d$: each action increments or decrements one coordinate or stays put. In the MDP $M_{s^\star}$ with goal $s^\star \in \{-1,1\}^d$, every action costs $1/d$ except staying put at $s^\star$, which costs $0$. Then $v^\star(s) = -\tfrac1d \lVert s - s^\star\rVert_1$, and since $|x - x^\star| = 1 - x x^\star$ for $x \in \{-1,0,1\}$ and $x^\star \in \{-1,1\}$, this equals $\langle \varphi(s), \theta^\star\rangle$ with $\varphi(s) = (1, s/d)$ and $\theta^\star = (-1, s^\star)$.

A test MDP $M_\emptyset$ with all costs $1/d$ is used to choose $s^\star$ adversarially. Some $s^\star$ is among the first $2^{d-1}$ distinct states the planner encounters in $M_\emptyset$ with probability at most $1/2$, and the event that it is not has the same probability in $M_{s^\star}$, since the two MDPs differ only at $s^\star$. Each call encounters at most $\beta_{\mathrm{sim}} + 1$ new states, so on that event the planner takes at least $\lfloor 2^{d-1}/(\beta_{\mathrm{sim}}+1)\rfloor$ actions of cost $1/d$ before reaching $s^\star$. This gives the bound.

## Remarks

The source's claims beyond the statement above.

The source's Theorem 3.1 states the bound for $d$-dimensional features with $2d-1$ actions as $\delta \ge 2^{d-2}/(d(\beta_{\mathrm{sim}}+1)) - 1$; the inequality above is the one its proof in Appendix B establishes, for features of dimension $d+1$ on the $d$-dimensional grid.

In the fixed-horizon setting with a constant number $A$ of actions, the source gives a planner, TensorPlan, that is sound for $B$-bounded realizable $v^\star$ with $\mathrm{poly}((dH/\delta)^A, B)$ queries per episode (Theorem 4.2 and Corollary 4.3); whether its computation cost is similarly bounded is left open there (Abstract).

Realizing $v^\star$ is weaker than realizing $q^\star$: even with $v^\star$ known, picking a good action among $A$ needs $\Omega(A)$ queries (Section 1).

## Sources

- G. Weisz, P. Amortila, B. Janzer, Y. Abbasi-Yadkori, N. Jiang and Cs. Szepesvári, "On Query-efficient Planning in MDPs under Linear Realizability of the Optimal State-value Function", Conference on Learning Theory (COLT 2021), Proceedings of Machine Learning Research 134 (2021), 4355–4385: Section 2 (infinite-horizon total-reward setting), Section 2.1 (feature maps and realizability), Section 2.2 (local planning and per-state query cost), Theorem 3.1 and Appendix B (the construction and the explicit inequality stated here), Theorem 4.2 and Corollary 4.3 (TensorPlan). <https://proceedings.mlr.press/v134/weisz21a.html>. Also arXiv:2102.02049, <https://arxiv.org/abs/2102.02049>.
