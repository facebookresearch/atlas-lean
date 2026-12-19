# No control state is a single-choice subtype of the empty queue

For every queue machine $M$ with state set $Q$, and every $q\in Q$, let $E(q,\varnothing)$ be its control type started at $q$ with no visited states, and let $D(\varepsilon)$ encode the empty word over its queue alphabet. Then the pair does not belong to the asynchronous single-choice relation:

$$
E(q,\varnothing)\not\ll D(\varepsilon).
$$

## Depends on

- [The asynchronous single-choice relation](single-choice-relation.md)
- [Session type encoding finite queue-machine control](control-encoding.md)
- [Session type encoding a queue word](queue-encoding.md)

## Proof depends on

- [The input and recursion clauses of asynchronous subtyping](../asynchronous-subtyping-of-binary-session-types.md)

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, first observation in the proof of Theorem 3.1, only-if direction ([arXiv:1611.05026v3, p. 16](https://arxiv.org/pdf/1611.05026v3#page=16)).
