# Output-sensitive online construction of the suffix trie

For a string $T$ over a fixed alphabet, Ukkonen’s suffix-trie algorithm constructs the trie online in time proportional to its size, including the root. After reading each symbol, the ordinary states and arcs are those of the trie of the scanned prefix. The final-state marks for the finished string can be obtained by walking the suffix links from the full string to the root. A trie has at most one state per substring and can have quadratic size in the text length; for example, $a^k b^k$ has the $k^2$ distinct substrings $a^i b^j$ for $1\le i,j\le k$.

When a symbol $a$ is appended, every newly occurring substring ends with that symbol and is obtained by extending a suffix of the old prefix. Visit the suffixes from longest to shortest using suffix links, adding the missing $a$-arcs and their new states until the first existing $a$-arc, or the auxiliary sentinel. If a suffix already has the arc, its shorter suffixes have it as well, because their extensions are suffixes of that existing substring. Link the newly created states in the same longest-to-shortest order, ending at the target of the first existing arc. Each visit other than the final test in a phase creates a state. With constant-time transition lookup, the total work is bounded by the number of states and the number of input symbols; the latter is at most the number of non-root states because all nonempty prefixes occur. One operation per new state is also necessary to construct the explicit trie.

## Depends on

- [Suffix trie](suffix-trie.md)
- [The word-RAM model](../../../../TheoryOfComputation/parameterized-and-fine-grained-complexity/fine-grained-and-exponential-complexity/fine-grained-hypotheses/the-word-ram-model.md): constant-time transitions over the fixed alphabet.

## Sources

- E. Ukkonen, On-line construction of suffix trees, Algorithmica 14 (1995), 249–260, Section 2, Algorithm 1 and Theorem 1. <https://doi.org/10.1007/BF01206331>
