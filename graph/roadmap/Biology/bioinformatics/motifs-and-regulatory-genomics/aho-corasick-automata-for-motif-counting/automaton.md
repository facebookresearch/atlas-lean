# Aho–Corasick automaton

For a list `W` of keywords over an alphabet `α`, `automaton W` is
the deterministic automaton (a Mathlib `DFA`) with states `State W`, start state the empty word,
accepting states the keywords, and transition from a state `u` on a letter `a` to
`stateSpec W (u ++ [a])`, the longest suffix of the word `u a` that is empty or a prefix of some
keyword.

## Sources

- M. E. Lladser, M. D. Betterton and R. Knight, arXiv:0704.3221 (2007), Section 4.5, definition of Aho–Corasick automata, after A. V. Aho and M. J. Corasick, Communications of the ACM 18 (1975), 333–340.
