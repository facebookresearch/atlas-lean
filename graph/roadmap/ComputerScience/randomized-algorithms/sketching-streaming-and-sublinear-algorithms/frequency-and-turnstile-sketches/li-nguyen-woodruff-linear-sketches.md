# Li–Nguyen–Woodruff: turnstile streaming algorithms might as well be linear sketches

Li, Nguyen and Woodruff proved that every randomized turnstile streaming algorithm on sufficiently long streams can be simulated, with only a logarithmic-factor space overhead, by one that stores a linear sketch of the frequency vector, so lower bounds for linear sketches apply to all turnstile algorithms.

**Theorem (Li–Nguyen–Woodruff, 2014).** Consider randomized one-pass streaming algorithms in the turnstile model on $[n]$: the input is a stream of updates $(i, \pm 1)$ with $i \in [n]$, and the algorithm must output a (possibly approximate, randomized) answer to a fixed problem about the final frequency vector $f \in \mathbb{Z}^n$, whose coordinates are promised to lie in $\{-m, \dots, m\}$. Suppose such an algorithm is correct with probability at least $1 - \delta$ on every stream satisfying the promise, of every length, including streams whose intermediate frequency vectors leave $\{-m, \dots, m\}^n$, and uses $S$ bits of memory. Then there is an algorithm for the same problem, with error probability $O(\delta)$, whose memory consists only of the linear sketch $A f \bmod q$ (coordinatewise reduction of the integer vector $A f$ modulo positive integers $q_1, \dots, q_r$), for an integer matrix $A$ with $r$ rows and moduli $q$ drawn from a distribution that does not depend on the stream, and whose space exceeds $S$ by at most a factor logarithmic in $n$ and $m$.

## Expansion

The proof views the algorithm's state space and transitions as a finite automaton over the group $\mathbb{Z}^n$ of updates. Because the algorithm must work on arbitrarily long streams, one can restrict to states that are reachable from themselves in many ways and show that, after a random walk to a suitable starting state, the states reachable from it form a structure on which the transition function factors through a quotient of $\mathbb{Z}^n$ by a lattice. The lattice can be described by an integer matrix, so the state determines and is determined (for correctness purposes) by $A f$ modulo the lattice, yielding the linear sketch.

Key unstated prerequisites needed before this node is ready for formalization:

- Turnstile streams, linear sketches and space complexity.
- Automata over abelian groups and lattice quotients of $\mathbb{Z}^n$.
- Derandomization of starting states and success-probability bookkeeping.

## Depends on

- [Turnstile streams, support size and linear sketches of a frequency vector](../optimal-distinct-elements-and-lp-sampling/turnstile-streams-and-support-size.md)
- [Linear sketch](../optimal-distinct-elements-and-lp-sampling/linear-sketch.md)
- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Proof depends on

- [Turnstile streams, support size and linear sketches of a frequency vector](../optimal-distinct-elements-and-lp-sampling/turnstile-streams-and-support-size.md)
- [Linear sketch](../optimal-distinct-elements-and-lp-sampling/linear-sketch.md)

## Sources

- Y. Li, H. L. Nguyen and D. P. Woodruff, “Turnstile streaming algorithms might as well be linear sketches”, *Proceedings of the 46th Annual ACM Symposium on Theory of Computing (STOC 2014)* (2014), 174–183, [doi:10.1145/2591796.2591812](https://doi.org/10.1145/2591796.2591812) (main theorem).
