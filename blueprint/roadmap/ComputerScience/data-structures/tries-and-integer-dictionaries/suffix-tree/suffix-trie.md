# Suffix trie

For a finite string $T$, the suffix trie of $T$ has one ordinary state for each distinct substring of $T$, including the empty string at the root. From the state labelled $x$ there is an arc labelled $a$ to $xa$ exactly when $xa$ is a substring of $T$. Marking the states whose labels are suffixes of $T$, including the root, makes the paths accepted from the root spell precisely the suffixes. A suffix that is a prefix of a longer suffix can end at an internal state.

The suffix link of the state labelled $ax$, for a symbol $a$, points to the state labelled $x$. These links form a tree directed toward the root: each non-root state has one link and its label gets shorter by one. The construction convention adds an auxiliary state $\bot$, gives the root a link to $\bot$, and gives $\bot$ an arc to the root for each alphabet symbol. The auxiliary state is not a substring state and its arcs are not trie edges.

## Sources

- E. Ukkonen, On-line construction of suffix trees, Algorithmica 14 (1995), 249–260, Section 2. <https://doi.org/10.1007/BF01206331>
