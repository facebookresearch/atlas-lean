# The Tarhio–Ukkonen lower-bound family

For two distinct symbols $a,b$ and an integer $h\ge 1$, let $b^h$ denote $h$ copies of $b$. Consider the three input words

$$
S_h=\{ab^h,\;b^h b,\;b^h a\}.
$$

A shortest string containing all three as contiguous substrings is $ab^h b a$, of length $h+3$. GREEDY, which repeatedly merges an ordered pair of distinct words with maximum suffix–prefix overlap, can return $ab^h a b^h b$, of length $2h+3$. It can also return the shortest string: the choice between tied first merges matters. Thus the longer output has length ratio $(2h+3)/(h+3)$, approaching $2$ as $h$ increases. This is a family of lower-bound examples, not a universal upper bound.

## Depends on

- [Outputs of a greedy execution](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md)
- [Common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/is-superstring.md)
- [Length of a shortest common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)

## Proof depends on

None.

## Sources

- J. Tarhio and E. Ukkonen, [*A greedy approximation algorithm for constructing shortest common superstrings*](https://doi.org/10.1016/0304-3975(88)90167-3), Theoretical Computer Science 57 (1988), Example 7 and the paragraph following it ([authors' copy](https://users.aalto.fi/~tarhio/papers/greedy.pdf)).
