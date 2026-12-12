# Removing a contained input word

Let $S$ be a finite set of strings over an alphabet, and suppose $x,y\in S$ are distinct and $x$ is a contiguous substring of $y$. Then $S$ and $S\setminus\{x\}$ have exactly the same shortest common superstrings. A shortest common superstring is a string of minimum length among those containing every input string as a contiguous substring.

## Depends on

- [Common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/is-superstring.md)
- [Length of a shortest common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)

## Proof depends on

None.

## Sources

- J. Tarhio and E. Ukkonen, [*A greedy approximation algorithm for constructing shortest common superstrings*](https://doi.org/10.1016/0304-3975(88)90167-3), Theoretical Computer Science 57 (1988), §2, Lemma 1 ([authors' copy](https://users.aalto.fi/~tarhio/papers/greedy.pdf)).
