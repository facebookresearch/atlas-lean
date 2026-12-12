# Lower bound for learning low-rank MDPs without realizable embedding classes

Let $M \ge 1$
and $n$ be natural numbers with $2 n \le M$, and consider the two-stage episodic Markov decision
processes on the $M + 3$ states of `LowRankLowerBound.State M` (a starting state `start`, $M$
states `mid j`, and two states `good` and `bad`) with the two actions of `Bool`, given by
probability mass functions $P_0(\cdot \mid x, a)$ and $P_1(\cdot \mid x, a)$ for
their two stages: the process starts in `start` with the single action `false` at time $0$, draws
$x_1 \sim P_0(\cdot \mid \mathrm{start}, \mathrm{false})$ and, after the action $a_1$,
$x_2 \sim P_1(\cdot \mid x_1, a_1)$. The reward is $R(x_2)$, $1$ at `good` and $0$ elsewhere
(`LowRankLowerBound.reward`), and the value of a policy $\pi$, a probability mass function
$\pi(\cdot \mid x)$ on the actions for each state $x$, is the expected reward when
$a_1 \sim \pi(\cdot \mid x_1)$ (`twoStageValue`). An algorithm collects $n$ episodes: in episode
$k + 1$ it draws $a_1$ from a law $\mathrm{act}(k, o, x_1)$, given the observations
$o = ((x_1, a_1, x_2)_i)_{i < k}$ of the first $k$ episodes and the current state $x_1$, and then it
outputs a policy $\hat\pi$ drawn from a probability mass function $\mathrm{out}(o)$ on the policies,
given the observations $o$ of the $n$ episodes, whose law is `twoStageHistoryLaw`. This covers
every algorithm whose output takes countably many values given its observations, in particular
every algorithm that outputs a deterministic policy. For every such algorithm there are $P_0$ and
$P_1$ such that:

1. the state of stage $1$ is one of the states `mid j` and that of stage $2$ is `good` or `bad`:
   $P_0(\cdot \mid \mathrm{start}, \mathrm{false})$ is supported on the states `mid j`, and every
   $P_1(\cdot \mid x, a)$ on $\{\mathrm{good}, \mathrm{bad}\}$;
2. the kernels $T_h(\cdot \mid x, a) = P_h(\cdot \mid x, a)$ form a low-rank MDP of dimension $2$
   (`IsLowRankMDP`);
3. every policy has value at most $1$, and some policy has value $1$;
4. with probability at least $1/8$, over the observations and the output, the policy $\hat\pi$ is at
   least $1/8$-suboptimal: its value is at most $1 - 1/8$.

Proof idea: stage $0$ moves to a state `mid j` uniformly at random, and for a vector $v$ of good
actions the action $v_j$ at `mid j` leads to `good` and the other one to `bad`. The observations do
not depend on $v_j$ unless they visit `mid j`, which the $n$ episodes miss with probability
$(1 - 1/M)^n \ge 1/2$. Pairing $v$ with $v$ flipped at $j$ shows that the expected suboptimality of
$\hat\pi$, averaged over $v$, is at least $1/4$; for a $v$ where it is at least $1/4$, a
suboptimality with values in $[0, 1]$ is at least $1/8$ with probability at least $1/8$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Proposition 5 in Appendix A.2 and its proof, a low-rank MDP over $M$ states (those of stage $1$) with rank $2$ and horizon $2$; Section 2 cites it for the claim that the low-rank assumption alone, without Assumption 1, does not give performance guarantees independent of the size of the state space.
