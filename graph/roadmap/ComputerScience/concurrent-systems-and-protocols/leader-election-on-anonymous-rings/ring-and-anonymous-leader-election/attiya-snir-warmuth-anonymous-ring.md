# Attiya–Snir–Warmuth computing on anonymous rings

On an oriented anonymous ring of known size n, a function is computable exactly when it is invariant under rotations of the inputs; every computable function costs O(n²) messages asynchronously and O(n log n) synchronously, and these bounds are tight for specific functions on infinitely many ring sizes.

**Theorem (Attiya, Snir and Warmuth, 1988).** Consider $n \ge 2$ indistinguishable processors arranged on a ring: they have no identifiers, run the same deterministic program, each holds an input value from a finite set, all know $n$, and they communicate by messages with their two ring neighbours. The ring is *oriented* if every processor knows which of its neighbours is clockwise, consistently around the ring. In the synchronous model all processors start in the same round unless stated otherwise; *start synchronization* is the task, for processors that wake up at different rounds, of reaching a round in which all enter a designated state simultaneously. A function $f$ of the input vector is *computable* if some such algorithm makes every processor output $f$ of the inputs.

1. (Characterization.) On oriented rings of known size $n$, in either model, $f$ is computable if and only if $f(x_0, \dots, x_{n-1}) = f(x_1, \dots, x_{n-1}, x_0)$ for all inputs (invariance under rotations); on unoriented rings it is computable if and only if it is in addition invariant under reflection of the input vector.
2. (Asynchronous rings.) Every computable function can be computed with $O(n^2)$ messages, and for infinitely many $n$ every algorithm computing AND, SUM, or an orientation of the ring sends $\Omega(n^2)$ messages in the worst case.
3. (Synchronous rings.) Every computable function can be computed with $O(n \log n)$ messages, and a ring can be oriented and start-synchronized within the same bound. For infinitely many ring sizes $n$ (those of the source's construction), every synchronous algorithm computing XOR, SUM, an orientation, or a start synchronization sends $\Omega(n \log n)$ messages, so these bounds are $\Theta(n \log n)$ for those sizes.

## Expansion

For the characterization, if $f$ is not rotation-invariant, the input vectors $x$ and its rotation give each processor of one ring the same view as the corresponding processor of the other, so outputs coincide although $f$ differs; conversely, with known $n$ and orientation each processor can collect the whole input sequence starting from itself, which is a rotation of the input vector, and evaluate $f$. Without orientation, collected sequences may be reversed, which is why reflection invariance is needed. Collecting the sequence costs $O(n^2)$ messages asynchronously, and the asynchronous lower bound shows that for AND, SUM and orientation no algorithm can do better on suitable inputs. In the synchronous model processors can save messages by staying silent, which brings the cost to $O(n \log n)$. The synchronous lower bound uses input sequences built from square-free words, which keep long stretches of the ring locally indistinguishable so that many processors must keep communicating for many rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Anonymous rings of known size, orientation, and synchronous versus asynchronous message passing.
- Views of processors and invariance of computable functions under rotations and reflections.
- Message-saving by silence in the synchronous model.
- Square-free words and the synchronous lower-bound construction.

## Depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)

## Proof depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Symmetry is preserved on an anonymous ring](../ring-state-const.md)
- [Square-free infinite ternary word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-infinite-ternary-square-free-word.md)

## Sources

- Hagit Attiya, Marc Snir and Manfred K. Warmuth, "Computing on an anonymous ring", Journal of the ACM 35(4) (1988), 845–875, [https://doi.org/10.1145/48014.48247](https://doi.org/10.1145/48014.48247) (main results, stated in the abstract).
