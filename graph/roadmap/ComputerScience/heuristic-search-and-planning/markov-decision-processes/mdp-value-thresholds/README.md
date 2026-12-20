# MDP value thresholds

How hard is it to decide whether a policy can earn a given expected reward from one initial state? Two P-completeness results answer this question for explicit finite Markov decision processes:

- [Finite-horizon value thresholds](finite-horizon-p-completeness.md) use an undiscounted sum over a unary number of stages. Backward induction gives the upper bound.
- [Discounted value thresholds](discounted-p-completeness.md) use an infinite sum with a rational discount strictly between zero and one. Linear programming gives the upper bound.

Papadimitriou and Tsitsiklis use the same circuit to prove both lower bounds. Start at the output. At an OR gate the controller chooses a wire; at an AND gate chance chooses one of the two wires with equal probability. A false input costs one, a true input costs nothing, and both lead to a cost-free absorbing state. A true circuit lets the controller avoid all false inputs; a false circuit does not. The test is whether optimal cost is at most zero, or equivalently whether optimal reward is at least zero when reward is minus cost.

- [Monotone circuit value is P-complete](monotone-circuit-value.md)
- [Encoding the circuit process](circuit-process-encoding.md)
- [The discounted circuit test](discounted-circuit-test.md)
- [Bit complexity of finite-horizon backward induction](backward-induction-bit-cost.md)

The [finite-horizon circuit test](../pt87-finite-horizon-iff.md) gives the corresponding undiscounted equivalence.

## The retired page’s time-layered proof

The retired roadmap page gave a different reduction from the zero-cost construction of Papadimitriou and Tsitsiklis. It first converts an ordinary circuit to a monotone one by pairing each gate with its complement and applying De Morgan’s laws, as in the [monotone circuit value proof](monotone-circuit-value.md).

Let the monotone circuit have $N$ entries and output $g_0$. Set $H=N+1$, start at $(g_0,0)$, and use one state $(g,t)$ for each entry $g$ and each layer $0\le t\le H$. Before the last layer, every transition advances one layer: at an OR gate the controller chooses an input wire, at an AND gate a fair coin chooses a wire, and at an input the process stays with that input. The only reward is $1$ at a true input at stage $H-1$. Layer $H$ is absorbing and pays nothing.

Let $p$ be the largest probability of being at a true input at stage $H-1$. Every path reaches an input in time because the circuit references only earlier entries. Induction on the gates takes the maximum at OR and the mean at AND, so $p=1$ exactly when the output is true. The optimal undiscounted value is $p$; with discount $0<\gamma<1$ it is $\gamma^{H-1}p$, since the reward time is fixed. Thus the respective thresholds are $1$ and $\gamma^{H-1}$. The gate and layer indices can be enumerated in log space. For discounted hardness, fix $\gamma=1/2$: the second threshold is $1/2^{H-1}$, whose binary denominator is a one followed by $H-1$ zeros.

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, [*The Complexity of Markov Decision Processes*](https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf), Mathematics of Operations Research 12 (1987), 441–450, §2 and Theorem 1, pp. 443–445.
- M. L. Littman, T. L. Dean and L. P. Kaelbling, [*On the Complexity of Solving Markov Decision Problems*](https://arxiv.org/pdf/1302.4971), UAI 1995, §§2–4.1. Their §3 attributes P-completeness under the expected-cost-to-target, discounted and average-cost criteria to Papadimitriou and Tsitsiklis; §4.1 gives the discounted linear program.
