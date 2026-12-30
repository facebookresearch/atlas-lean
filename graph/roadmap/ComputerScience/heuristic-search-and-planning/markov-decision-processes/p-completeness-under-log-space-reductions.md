# P-completeness under log-space many-one reductions

A decision problem $B$ on bitstrings is **P-complete** under log-space many-one reductions if both of the following hold:

1. $B$ belongs to P.
2. For every decision problem $A$ in P, there is a log-space computable function $f$ from bitstrings to bitstrings such that, for every bitstring $x$, $A$ accepts $x$ if and only if $B$ accepts $f(x)$.

The second condition alone is **P-hardness** under these reductions. The function may depend on $A$ and must preserve the answer on all inputs, not just yes-instances.

## Depends on

- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Log-space many-one reductions](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

None.

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, *The Complexity of Markov Decision Processes*, Mathematics of Operations Research 12(3), 1987, §2, pp. 442–443 (P, reducibility and completeness). <https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf>
