# Strongly polynomial algorithms for Markov decision processes

A finite discounted Markov decision process with $N \ge 1$ states, nonempty action sets, $M$ total state-action pairs, rational transition probabilities and rewards, and a rational discount factor $0 \le \gamma<1$ can be solved by linear programming in a number of arithmetic operations polynomial in $N$, $M$ and the bit size $B$ of the input. An
algorithm is *strongly polynomial* if the number of arithmetic operations is bounded by a polynomial in $N$ and
$M$ alone, with intermediate rational encodings of bit length polynomial in the input bit length.

**Question posed by the cited sources.** Is there a strongly polynomial algorithm for finite discounted Markov decision processes in
which the discount factor is part of the input (and, similarly, for average-reward processes)?

**Status (as of the sources below).** For every fixed discount factor, policy iteration is strongly polynomial
(Ye; Hansen, Miltersen and Zwick). A strongly polynomial algorithm for linear programming would yield one for
Markov decision processes; the converse is open. The general question for Markov decision processes is
distinct from strongly polynomial linear programming.

## Expansion

A good expansion separates:

1. Finite rationally encoded discounted and average-reward models, including the admissible policies, reward
    criterion, input bit length, and whether the discount factor is fixed or is part of the input. Keep
    any unichain hypothesis on a cited average-reward result explicit.
2. Optimality equations, policy iteration, and the linear-programming and occupancy-measure formulations,
    with the fixed-discount iteration bounds recorded as results with their discount-factor dependence.
3. The arithmetic-operation model used to ask the strongly polynomial question, with rational bit-size
    requirements stated explicitly, and the reduction from strongly polynomial linear programming to the
    corresponding Markov decision problem.
4. The unrestricted question as a research node, not as an established theorem. Resolving the discounted
    question does not by itself resolve a differently specified average-reward variant or the converse
    reduction to linear programming.
5. The cost of using a rational LP solver for the discounted problem. Bound the LP dimensions and the
    operations to construct the LP and recover an optimal policy by polynomials in $N$ and $M$ alone,
    and intermediate bit lengths by a polynomial in $B$. For policy iteration, give separate operation
    and bit-length bounds for exact policy evaluation, improvement and the stopping test.
6. For average reward, specify the limit convention and the initial states from which optimality is required.
    Distinguish [verification given a Bellman solution](../../machine-learning/reinforcement-learning/markov-decision-processes/average-reward-verification.md)
    from [existence under strong connectivity](average-reward-optimality-equation.md).

This page records the questions and results in the cited sources, not a certification of their present status.

## Depends on

- [Markov decision process](../value-iteration/mdp.md)
- [Stochastic transitions](../value-iteration/stochastic.md)
- [History-dependent randomized policies and trajectory laws](history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [Optimal value of a discounted Markov decision process](../value-iteration/optimal-value.md)
- [Switching rules for discounted policy iteration](complexity-of-discounted-policy-iteration/discounted-policy-switches.md)
- [Strongly polynomial linear programming](../../../TheoryOfComputation/polynomial-time-problems/strongly-polynomial-linear-programming.md): the question used for comparison.

## Proof depends on

- [LP formulation and occupancy-measure duality](lp-formulation-and-occupancy-measure-duality.md): discounted model with a common action set.
- [Deterministic stationary policies suffice](deterministic-stationary-policies-suffice.md): optimality of a policy greedy for the discounted optimal value.
- [Polynomial-time rational LP optimization](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md): time polynomial in the LP's encoding size.
- [Ye's bound for Howard's policy iteration and Simplex-PI](complexity-of-discounted-policy-iteration/ye-policy-iteration-bound.md): policy updates for $0<\gamma<1$.
- [Howard's iteration bound including zero discount](complexity-of-discounted-policy-iteration/howard-iteration-bound-with-zero-discount.md): the target covering $\gamma=0$.

## Sources

- M. L. Littman, T. L. Dean and L. P. Kaelbling, *On the complexity of solving Markov decision problems*, UAI 1995; arXiv:1302.4971, §2. <https://arxiv.org/abs/1302.4971>
- J. Huang, *Recent progress on the complexity of solving Markov decision processes* (survey write-up, Cornell ORIE), §2.3.1 and §3. <https://people.orie.cornell.edu/jh2543/prelimWriteup.pdf>
