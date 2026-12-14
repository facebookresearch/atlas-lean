# Right-language equivalence in a suffix trie

In the suffix trie of $T$, call an ordinary state essential if its label is a prefix of $T$, or if at least two ordinary suffix links point to it. Two ordinary states have the same set of accepted continuations exactly when one occurs on the other's suffix-link path and, when following that path from the starting state to the other state, no state after the starting state on this subpath is essential. A state is equivalent to itself by the length-zero subpath. The auxiliary state is not considered. Each ordinary state's right language is the left quotient of the suffix language by its label. The right languages of ordinary states are exactly the nonempty left quotients of the suffix language.

For an ordinary substring state $x$, each occurrence ending at a cut $j$ in $T$ contributes the continuation $T_{>j}$, namely the suffix after that cut. Its length determines the cut, so equal right languages are equivalent to equal sets of ending cuts. The prefix ending at cut $j$ has a suffix-link path through $x$ exactly when $x$ occurs ending at that cut. Thus the ending cuts of a state are the prefix-marked states in its reverse-link subtree. Every such subtree contains a marked state since its label occurs in $T$. Incomparable subtrees therefore give disjoint nonempty sets. For comparable states, the sets are equal exactly when the upward path from the lower state adds no cut from an off-path child and adds no prefix mark of its own: each following state on the subpath has exactly one reverse-link child and is not prefix-marked. This is the stated essential-state condition.

## Expansion

Statement prerequisites:

- [Suffix trie](suffix-trie.md): final states, substring labels and the suffix links.
- [Minimized DFA](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/minimal-deterministic-automaton/minimized-dfa.md): its reachable continuation languages are the states of the minimized automaton.

Proof prerequisites:

- [Accessible separated DFAs are minimal](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/is-minimal-automaton-of-dfa-of-separated.md): the reachable quotient, completed by a rejecting sink when needed, separates the distinct continuation languages.

## Sources

- E. Ukkonen, On-line construction of suffix trees, Algorithmica 14 (1995), 249–260, Section 5, Theorem 3. <https://doi.org/10.1007/BF01206331>
