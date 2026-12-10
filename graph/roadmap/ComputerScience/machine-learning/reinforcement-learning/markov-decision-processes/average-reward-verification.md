# Average-reward optimality from a Bellman solution

Assume nonempty finite states and actions, with all actions available
in every state. Rewards may be arbitrary real numbers. Transition
weights are nonnegative and sum to one for each state-action pair.
This theorem has a stochasticity hypothesis. Let the scalar `ρ` and
real state potential `v` satisfy, for every current state `s`,
`ρ + v s = max over a of [r s a + ∑ over s' of P (s' | s, a) * v s']`.
Here `r s a` is the reward in state `s` for action `a`, and
`P (s' | s, a)` is the probability of next state `s'` from `s` under
`a`. For `N > 0`, the finite-horizon expected mean is the sum of
expected stage rewards for `t < N`, divided by `N`; at `N = 0` it is
zero. Upper gain is the limsup of those means. `optimalGain` is the
maximum over starting states of the supremum of upper gain over all
randomized history-dependent policies. Then (1) every such policy has
upper gain at most `ρ` from each start state; (2) from each start
state, the expected means under the stationary policy from
`greedy M 1 v` converge ordinarily to `ρ`; (3) `ρ` equals
`optimalGain`; (4) that stationary policy has upper gain equal to
`optimalGain` from each start state. Source: Lattimore and Szepesvári,
*Bandit Algorithms*, §38.2, Theorem 38.2(b), p. 518. The book assumes
strong connectivity and rewards in [0, 1]; this conditional statement
assumes neither, provided a Bellman solution is given.
