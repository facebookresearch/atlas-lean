# Alon–Krivelevich–Newman–Szegedy: regular languages are testable

Alon, Krivelevich, Newman and Szegedy proved that for every regular language $L$ and every $\varepsilon > 0$, membership in $L$ can be tested with a number of queries depending only on $\varepsilon$ and the automaton of $L$, not on the word length.

**Theorem (Alon–Krivelevich–Newman–Szegedy, 2001).** Let $L$ be a regular language over a finite alphabet $\Sigma$, recognized by a deterministic finite automaton with $m$ states. For an integer $n \ge 1$ and $\varepsilon \in (0, 1]$, a word $w \in \Sigma^n$ is *$\varepsilon$-far* from $L$ if every word of $L \cap \Sigma^{n}$ differs from $w$ in at least $\varepsilon n$ positions; in particular, if $L \cap \Sigma^{n} = \emptyset$, every $w \in \Sigma^n$ is $\varepsilon$-far from $L$, and a word of $L$ is never $\varepsilon$-far from $L$, so the two cases below are disjoint. There is a randomized algorithm that, given $\varepsilon$, $n$ and query access to the letters of a word $w \in \Sigma^n$, makes at most $c_L \cdot \varepsilon^{-1} \log^{c}(2/\varepsilon)$ queries, where $c$ is an absolute constant and $c_L$ depends only on $L$ (through its automaton) and not on $n$; it always accepts if $w \in L$, and rejects with probability at least $2/3$ if $w$ is $\varepsilon$-far from $L$. (If $\varepsilon n < 1$, the algorithm may read all of $w$; its query count is also at most $n$.)

## Expansion

First reject if the automaton accepts no word of the given length, and read the whole word if $\varepsilon n<1$. Otherwise the proof analyzes the automaton's state graph and its strongly connected components: consider each way in which an accepting path of length $n$ can pass through these components, with the entry and exit states, the positions of the changes and the path lengths modulo the periods fixed. Relative to each such proposal, a word far from $L$ must contain many disjoint short subwords that cannot be read as proposed, because otherwise the word could be repaired by local modifications within each component, using the periodicity of path lengths in strongly connected components. Different proposals can have different obstructions, and there need not be many subwords that no accepted word contains at that place: for $L = 0^*1^*$ the word of $m$ ones followed by $m$ zeros is $\frac12$-far from $L$, but only a subword across the one descent is impossible by itself. The tester samples random subwords of geometrically varying lengths and checks whether they can all be read consistently with one accepting path of length $n$; the counting of disjoint witnesses for each proposal yields the $\tilde O(1/\varepsilon)$ query bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Regular languages, deterministic finite automata and their strongly connected components.
- Hamming distance from a language and one-sided property testing of strings.
- Periodicity of path lengths in strongly connected digraphs.

## Depends on

- [A deterministic automaton and its DFA accept the same language](../../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/minimal-deterministic-automaton/language-to-dfa.md)
- [Distance](../../../property-testing-of-graphs-and-functions/distance.md)

## Proof depends on

- [A deterministic automaton and its DFA accept the same language](../../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/minimal-deterministic-automaton/language-to-dfa.md)
- [Distance](../../../property-testing-of-graphs-and-functions/distance.md)

## Sources

- N. Alon, M. Krivelevich, I. Newman and M. Szegedy, “Regular Languages are Testable with a Constant Number of Queries”, *SIAM Journal on Computing* 30(6) (2001), 1842–1862, [doi:10.1137/s0097539700366528](https://doi.org/10.1137/s0097539700366528) (main theorem).
