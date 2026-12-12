# Discounted value thresholds are P-complete

A finite, fully observable Markov decision process is given by explicit, time-independent tables. Each state $s$ has a finite nonempty set of available actions. For each action $a$ at $s$, the tables specify a rational reward $r(s,a)$ and a rational probability distribution $P(s,a,\cdot)$ on the states. The input includes the initial state $s_0$, a rational discount $0<\gamma<1$, and a rational threshold $b$; all rational numbers are encoded in binary.

The following decision problem is P-complete under log-space many-one reductions: is

$$
V^*(s_0)=\max_{\pi}\;\mathbb E^{\pi}_{s_0}\!\left[\sum_{t=0}^{\infty}\gamma^t r(S_t,A_t)\right] \ge b\,?
$$

Here P-completeness means that the problem belongs to P and every problem in P reduces to it in logarithmic space. $S_t$ and $A_t$ are the state and action at time $t$, and $\pi$ chooses an available action from the state and time. Equivalently, in the sources' cost convention $c=-r$, the question is whether minimum expected discounted cost is at most $-b$.

## Depends on

- [Optimal value of a discounted Markov decision process](../../value-iteration/optimal-value.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Log-space many-one reductions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

- [Monotone circuit value is P-complete](monotone-circuit-value.md)
- [Encoding the circuit process](circuit-process-encoding.md)
- [The discounted circuit test](discounted-circuit-test.md)
- [Linear program for the optimal discounted value](../lp-formulation-and-occupancy-measure-duality.md)
- [Linear programs are solvable in polynomial time](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md)

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, [*The Complexity of Markov Decision Processes*](https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf), Mathematics of Operations Research 12 (1987), §2 and Theorem 1, pp. 443–445 (decision problem, reduction and discounted case).
- M. L. Littman, T. L. Dean and L. P. Kaelbling, [*On the Complexity of Solving Markov Decision Problems*](https://arxiv.org/pdf/1302.4971), UAI 1995, §§2–3 including footnote 1 (rational tables, discount as input, and P-completeness), and §4.1, equation (4) and its bit-complexity discussion (polynomial-time upper bound).
