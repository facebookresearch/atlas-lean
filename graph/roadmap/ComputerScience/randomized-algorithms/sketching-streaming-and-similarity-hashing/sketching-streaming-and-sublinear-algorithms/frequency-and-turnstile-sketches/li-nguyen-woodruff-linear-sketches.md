# Li–Nguyen–Woodruff: turnstile streaming algorithms might as well be linear sketches

Li, Nguyen and Woodruff proved that every randomized turnstile streaming algorithm on sufficiently long streams can be simulated, with only a logarithmic-factor space overhead, by one that stores a linear sketch of the frequency vector, so lower bounds for linear sketches apply to all turnstile algorithms.

**Theorem (Li–Nguyen–Woodruff, 2014).** Consider randomized one-pass streaming algorithms in the turnstile model on $[n]$: the input is a stream of updates $(i, \pm 1)$ with $i \in [n]$, and the algorithm must output a (possibly approximate, randomized) answer to a fixed problem about the final frequency vector $f \in \mathbb{Z}^n$, whose coordinates are promised to lie in $\{-m, \dots, m\}$. Suppose such an algorithm is correct with probability at least $1 - \delta$ on every stream satisfying the promise, of every length, including streams whose intermediate frequency vectors leave $\{-m, \dots, m\}^n$, and uses $S$ bits of memory. Then there is an algorithm for the same problem, with error probability $O(\delta)$, whose memory consists only of the linear sketch $A f \bmod q$ (coordinatewise reduction of the integer vector $A f$ modulo positive integers $q_1, \dots, q_r$), for an integer matrix $A$ with $r$ rows and moduli $q$ drawn from a distribution that does not depend on the stream, and whose space exceeds $S$ by at most a factor logarithmic in $n$ and $m$.

## Expansion

The proof views the algorithm's state space and transitions as a finite automaton over the group $\mathbb{Z}^n$ of updates. Because the algorithm must work on arbitrarily long streams, one can work with classes of states rather than with single states. Draw an edge from one state to another if a sequence of updates with net vector zero leads there, and take the strongly connected components of this graph that no edge leaves (the sink components); from every state a suitable walk with net vector zero reaches one of them. Start in a sink component, apply a sequence with net vector $v$, and append a sequence of net vector zero that enters a sink component again. The component reached depends only on the first component and on $v$: from a state reached in one way, a sequence with net vector $-v$ leads back into the first component, and from there the other way leads on, so two possible end components are reachable from each other with net vector zero and are the same. This defines an action of $\mathbb{Z}^n$ on the finitely many sink components. The vectors that fix the starting component form a lattice of finite index, and the coset of $f$ is encoded by integer linear forms reduced modulo positive integers, that is, by $A f \bmod q$; the simulation decodes from the component reached. This does not say that $f$ determines the memory state: an algorithm may, for example, also store the sign of the last update, and then two sequences with the same net vector end in different states.

Key unstated prerequisites needed before this node is ready for formalization:

- Turnstile streams, linear sketches and space complexity.
- Automata over abelian groups and lattice quotients of $\mathbb{Z}^n$.
- Sink components of the graph of transitions with net vector zero, and the action of $\mathbb{Z}^n$ on them.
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
