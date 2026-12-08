# Componentwise Bellman residual bound for a greedy policy

Let $S$ be a finite set of states, which may be empty, and $A$ a finite
nonempty set of actions. Consider a Markov decision process with real
one-step expected rewards $r(s,a)$ and transition probabilities
$P(s,a,s')\ge 0$ such that $\sum_{s'\in S}P(s,a,s')=1$ for every $(s,a)$.
Fix $0\le\gamma<1$. Write $T$ for the Bellman optimality operator,
$T_\sigma$ for the Bellman operator of a deterministic stationary policy
$\sigma:S\to A$, $V^\sigma$ for its value, and $V^*$ for the optimal value.
For each $\sigma$ write $P_\sigma$ for its transition matrix,
$P_\sigma(s,s')=P(s,\sigma(s),s')$, which is row-stochastic as the process
is stochastic. For a reward vector $c:S\to\mathbb R$, let $R_\sigma(c)$ be
the value of the Markov reward process with transition matrix $P_\sigma$,
discount $\gamma$ and reward $c$.

For any $W:S\to\mathbb R$, any deterministic stationary policy $\pi$ greedy
with respect to $W$ (so $T_\pi W=TW$), and any deterministic stationary
optimal policy $\pi^*$ (so $V^{\pi^*}=V^*$), the loss is bounded by

$$
0 \le V^*-V^\pi \le R_{\pi^*}(|TW-W|)+R_\pi(|TW-W|).
$$

Both inequalities and the absolute value are componentwise. The statement
allows every choice among tied maximizers for $\pi$.

## Proof

Put $e=TW-W$, the signed Bellman residual. By the policy Bellman equation
and the affine form of $T_\sigma$,

$$
V^\sigma-W=(T_\sigma W-W)+\gamma P_\sigma(V^\sigma-W).
$$

This is the Markov reward process Bellman equation with reward
$T_\sigma W-W$, so uniqueness gives
$V^\sigma-W=R_\sigma(T_\sigma W-W)$. For $\pi$ the reward is $e$; for
$\pi^*$ it is at most $e$, so monotonicity gives $V^*-W\le R_{\pi^*}(e)$.
Subtracting gives the signed comparison. Since $e\le |e|$ and
$-e\le |e|$, monotonicity and $R_\pi(-e)=-R_\pi(e)$ give

$$
0\le V^*-V^\pi\le R_{\pi^*}(e)-R_\pi(e)
    \le R_{\pi^*}(|e|)+R_\pi(|e|).
$$

The first inequality is optimality. At $\gamma=0$, $R_\sigma(c)=c$ for
every policy, so the signed comparison gives zero loss even if $e\ne 0$.

## Remarks

Munos writes $R_\sigma(c)$ as $(I-\gamma P_\sigma)^{-1}c$, in (4.6), and the
two agree. The Bellman equation for the process is
$(I-\gamma P_\sigma)R_\sigma(c)=c$
([The value of a Markov reward process solves its Bellman equation](../stochastic-policies-and-discounted-occupancy/mrp-value-eq.md)),
which gives a solution to $(I-\gamma P_\sigma)u=c$ for every $c$. The square
matrix is therefore invertible, so $R_\sigma(c)=(I-\gamma P_\sigma)^{-1}c$.

An optimal $\pi^*$ exists: one can take a policy greedy with respect to $V^*$
([A greedy policy for the optimal value is optimal](../../../artificial-intelligence/planning-and-decision-making/value-iteration/policy-value-greedy.md)).

## Sources

- R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561 (2007), [DOI 10.1137/040614384](https://doi.org/10.1137/040614384). [Author manuscript, HAL inria-00124685 v1](https://inria.hal.science/inria-00124685v1/document), §4.2, Lemma 4.3, equation (4.6).
