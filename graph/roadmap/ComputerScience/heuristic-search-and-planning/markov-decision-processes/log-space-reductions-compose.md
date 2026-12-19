# Composition of log-space many-one reductions

Let $A$, $B$ and $C$ be decision problems on bitstrings. Suppose $f$ is a log-space many-one reduction from $A$ to $B$ and $g$ is one from $B$ to $C$. Then $x \mapsto g(f(x))$ is a log-space many-one reduction from $A$ to $C$: it is computable in logarithmic work space and, for every bitstring $x$, $A$ accepts $x$ if and only if $C$ accepts $g(f(x))$.

## Depends on

- [Log-space computable functions](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md)
- [Log-space many-one reductions](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

None.

## Sources

- S. Vadhan, *CS 221: Computational Complexity, Lecture Notes 4*, Harvard University, February 3, 2010, notes by J. Pines, §6.4, Proposition 9 and Corollary 10, p. 5. <https://people.seas.harvard.edu/~salil/cs221/spring10/lec4.pdf>
