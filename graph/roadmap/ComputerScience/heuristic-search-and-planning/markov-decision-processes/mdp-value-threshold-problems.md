# MDP value-threshold problems

For each of two criteria, define a decision problem on bitstrings. The common data are a finite Markov decision process, an initial state $s$ and a rational threshold $b$. The process has $n \ge 1$ states and $m \ge 1$ actions available in every state. Its tables give the immediate reward $r(i,a)$ and the probability $p(i,a,j)$ of moving to state $j$ after action $a$ in state $i$. All entries are rational and independent of time. For each $i,a$, the probabilities are nonnegative and sum to $1$ over $j$.

A policy chooses an action as a function of the current state and time. The criterion specifies the last input field and the test:

- **Discounted.** The extra input is a rational $0 < \gamma < 1$. Accept if some policy has expected discounted reward at least $b$ from $s$, with the reward at time $t \ge 0$ weighted by $\gamma^t$.
- **Finite horizon.** The extra input is a nonnegative integer $H$ in unary. Accept if some policy has expected total reward at least $b$ from $s$ over the first $H$ steps, without discounting or a terminal payment. At $H=0$ the sum is zero.

**Encoding convention.** Use the canonical bitstring encoding of the tuple $(n,m,r,p,s,b,d)$, where $d$ is the extra input for the chosen criterion. States and actions are numbered from zero. The two tables are lists in lexicographic index order, with one entry per index tuple. Natural numbers use binary, rationals use a sign bit and binary numerator magnitude and positive denominator, and the unary field is a list of $H$ true bits. Reject every string that fails to decode or violates an input condition.

## Depends on

- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Bitstring encodings](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bitstring-encoding.md)
- [Rational number of an encoding](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/to-rat.md), restricted to positive denominators
- [Stochastic Markov decision process](../value-iteration/stochastic.md)
- [Value of a Markov policy](../optimality-of-stationary-policies/markov-value.md)
- [N-stage value of a Markov policy](../optimality-of-stationary-policies/n-stage-value.md), with zero terminal value and discount $1$ for the finite horizon

## Proof depends on

None.

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, *The Complexity of Markov Decision Processes*, Mathematics of Operations Research 12(3), 1987, §2, pp. 443–444 (decision version, policies and costs), and §3, p. 445 (horizon size). Costs here are the negatives of rewards. <https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf>
- M. L. Littman, T. L. Dean and L. P. Kaelbling, *On the Complexity of Solving Markov Decision Problems*, UAI 1995, §2, pp. 394–395, including footnote 1 and equation (2) (explicit rational tables and discount). <https://arxiv.org/abs/1302.4971v1>
- N. Balaji, S. Kiefer, P. Novotný, G. A. Pérez and M. Shirmohammadi, *On the Complexity of Value Iteration*, ICALP 2019, full version, §1, pp. 2–4, equation (1), and §§2–2.1, pp. 5–6 (rational rewards, horizon encoding and the $H$-step value, not the paper's first-action decision problem). <https://arxiv.org/abs/1807.04920v3>
