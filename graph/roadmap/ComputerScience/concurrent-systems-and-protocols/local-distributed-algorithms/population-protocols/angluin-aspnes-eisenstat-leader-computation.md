# Angluin–Aspnes–Eisenstat: with a leader, population protocols compute semilinear predicates in O(n log⁵ n) interactions

In probabilistic population protocols on the complete graph with a unique initial leader, every semilinear predicate is computed, with probability at least 1 − n^{−c}, within O(n log⁵ n) interactions, by simulating a register machine driven by epidemics and a phase clock.

**Theorem (Angluin, Aspnes and Eisenstat, 2008).** A *population protocol* consists of a finite state set $Q$, a nonempty set $X \subseteq Q$ of initial states, a transition function $(a, b) \mapsto (a', b')$ on ordered pairs of states and an output function from $Q$ to an output alphabet; a fixed protocol must work for populations of every size $n$, its number of states not depending on $n$. In the *probabilistic* model on the complete graph, each step draws an ordered pair $(i, j)$ of distinct agents uniformly at random and independently, and applies the transition function to their states. An execution *converges* to output $y$ at step $s$ if from step $s$ on every agent's state has output $y$; convergence of the outputs does not require that agents stop interacting or changing state. The population *has a leader* if every valid initial configuration contains exactly one agent in a designated leader state, the other agents holding the input. Then:

1. For every semilinear predicate $P$ and every $c > 0$ there is a probabilistic population protocol on the complete graph with a leader such that, for every valid initial configuration of $n \ge 2$ agents, with probability at least $1 - n^{-c}$ the execution converges to the correct value $P$ of the input counts within $O(n \log^5 n)$ interactions, the constant depending on $P$ and $c$. The source also gives a variant that is correct with probability $1$, obtained by combining this protocol with a slow protocol that stably computes $P$; that variant is not part of this statement.
2. A probabilistic population with an initial leader can simulate a virtual machine with a constant number of registers holding integers in $\{0, \dots, n\}$, whose steps assign constants $0$ or $1$, copy registers, add one register to another, multiply by a constant, test for zero, compare, subtract, and divide by a constant with remainder; an operation is valid only if its result stays in the allowed range (at most $n/2$ for addition and multiplication, so that no overflow occurs), and invalid operations are not used. For every fixed $c$, the probability that a single valid operation fails or takes more than $O(n \log^5 n)$ interactions is $O(n^{-c})$, and by a union bound a computation of polynomially many valid operations succeeds with probability $1 - O(n^{-c'})$ for $c'$ smaller by the degree of that polynomial.

Dividing by $n$, the $O(n \log^5 n)$ interactions are $O(\log^5 n)$ parallel time.

## Expansion

The register machine is driven by the leader. A one-way epidemic started by the leader infects all agents within $\Theta(n \log n)$ interactions with high probability, by comparison with the coupon collector problem; an epidemic-based phase clock lets the finite-state leader count off $\Theta(n \log n)$ interactions with high probability, and so detect when a broadcast epidemic has, with high probability, finished. Registers are stored in unary as counts of tokens spread over the agents, and each operation is a constant number of epidemic rounds of duplication, cancellation or probing, with binary search for subtraction and division, which costs $O(n \log^5 n)$ interactions per operation. A semilinear predicate is a Boolean combination of threshold and congruence predicates, each evaluated with $O(1)$ register operations, and the leader finally broadcasts the answer, after which all outputs agree. The phase clock can fail with small probability, which is why the guarantee is a high-probability one; a leader that switched to a backup answer merely when the backup had very likely converged could freeze a wrong output with positive probability, so the probability-one variant requires the source's separate combination argument and is not claimed here.

Key unstated prerequisites needed before this node is ready for formalization:

- The probabilistic population model with uniform random ordered pairs, convergence, and the definition of computing without error (correctness on every fair execution).
- Concentration bounds for one-way epidemics, through the coupon collector problem.
- The epidemic-based phase clock and its high-probability guarantees on phase lengths.
- The register representation and the duplication, cancellation and probing subroutines.
- Semilinear predicates as Boolean combinations of threshold and congruence predicates.

## Depends on

- [Semilinear set of vectors](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

- [Semilinear set of vectors](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)
- [Quantifier elimination for Presburger arithmetic](../../../../Logic/first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)

## Sources

- Dana Angluin, James Aspnes and David Eisenstat, "Fast computation by population protocols with a leader", *Distributed Computing* 21(3), 2008, 183–199, [https://doi.org/10.1007/s00446-008-0067-z](https://doi.org/10.1007/s00446-008-0067-z) (model; the epidemic and phase-clock simulation of a register machine; the high-probability computation of semilinear predicates).
