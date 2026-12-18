# Angluin-Aspnes-Eisenstat theorem: population protocols with a leader simulate register machines with polylogarithmic slowdown

A population protocol with one initial leader can simulate a register machine on agent counts, executing each instruction in polylogarithmic parallel time with high probability under the random scheduler.

Let a population of $n$ agents interact in uniformly random ordered pairs, with a unique initial leader and finite agent states. Let a register machine with a fixed finite program have registers whose values are stored as counts of agents carrying register tokens, bounded by $n$. Fix a constant $a>0$.

**Theorem (Angluin, Aspnes and Eisenstat, 2008).** Under the hypotheses above, there is a population protocol that, with probability at least $1-n^{-a}$, simulates each increment, decrement and zero-test instruction of the register machine correctly within $O(n\log^4 n)$ interactions; consequently every semilinear predicate is computable with a leader in $O(n\log^5 n)$ interactions with high probability:

$$
\Pr\bigl[\text{instruction simulated correctly within }C\,n\log^{4}n\text{ interactions}\bigr]\ \ge\ 1-n^{-a} .
$$

The constants depend on $a$ and on the program; the simulation extends to computations that use space logarithmic in the population size, with polynomially small error.

## Depends on

None.

## Proof depends on

- [Simulation of single-tape Turing machines by three-counter and four-counter machines](../../../../TheoryOfComputation/turing-machines/universal-machines/tag-and-counter-universality/minsky-four-counter-tm-simulation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Random scheduler, epidemics and their $\Theta(n\log n)$ completion times.
2. Leader-driven phase clocks measuring logarithmic parallel time.
3. Implementation of register increment, decrement and zero-test, with error analysis.
4. Assembly of the simulation theorem and the consequence for semilinear predicates.

## Sources

- [D. Angluin, J. Aspnes and D. Eisenstat, *Fast computation by population protocols with a leader*, Distributed Computing 21(3) (2008), 183-199.](https://doi.org/10.1007/s00446-008-0067-z)
