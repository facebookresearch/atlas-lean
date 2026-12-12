# Finite-horizon value thresholds are P-complete

Consider a finite, fully observable Markov decision process given by explicit tables. For each state $s$ and each of its finitely many available actions $a$ (at least one), the tables give a rational reward $r(s,a)$ and a rational probability distribution $P(s,a,\cdot)$ on the states. These data do not vary with time. The input also specifies an initial state $s_0$, a rational threshold $b$, and a horizon $H$ in unary. Rational data are written in binary. A policy $\pi$ chooses an action from the current state and the stage. Write $S_t$ and $A_t$ for the state and the chosen action at stage $t$.

The following decision problem is P-complete under log-space many-one reductions: is

$$
\max_{\pi}\; \mathbb E^{\pi}_{s_0}\!\left[\sum_{t=0}^{H-1} r(S_t,A_t)\right] \ge b\,?
$$

There is no terminal reward; the sum for $H=0$ is zero. P-completeness means that the problem is decidable in polynomial time and that every problem in P has a log-space many-one reduction to it. The upper bound is for unary $H$, not for a stationary table with a binary horizon. Papadimitriou and Tsitsiklis count costs at stages $0,\ldots,T$, i.e. $H=T+1$ stages, and minimize cost ($c=-r$). Their hardness construction has stationary tables and takes $T$ equal to the number of circuit entries.

## Depends on

- [Finite-horizon value of a policy](../finite-horizon-bellman-problems/finite-horizon-policy-value.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Log-space many-one reductions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

- [Monotone circuit value is P-complete](monotone-circuit-value.md)
- [Encoding the circuit process](circuit-process-encoding.md)
- [Correctness of the finite-horizon circuit reduction](../pt87-finite-horizon-policy-iff.md)
- [Backward induction attains the optimal finite-horizon value](../finite-horizon-bellman-problems/exists-finite-horizon-optimal-policy.md)
- [Bit complexity of finite-horizon backward induction](backward-induction-bit-cost.md)

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, [*The Complexity of Markov Decision Processes*](https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf), Mathematics of Operations Research 12 (1987), §2, pp. 443–444 (reductions, thresholds, policies and stage convention); Theorem 1 and the stationary construction and horizon-encoding distinction, pp. 444–445.
- M. Mundhenk, J. Goldsmith, C. Lusena and E. Allender, [*Complexity of Finite-Horizon Markov Decision Process Problems*](https://doi.org/10.1145/347476.347480), Journal of the ACM 47 (2000), §4 and §4.2.1, Theorem 4.11 (flat, fully observable processes, polynomially bounded horizons and time-dependent policies).
