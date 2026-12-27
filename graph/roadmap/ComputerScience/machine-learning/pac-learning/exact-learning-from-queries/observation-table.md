# Observation table for a regular language

Let $\Sigma$ be a fixed finite alphabet and $\Sigma^*$ the set of finite words on it,
including the empty word $\varepsilon$. Juxtaposition denotes concatenation, also applied
pairwise to sets of words. Treat a letter as a word of length one.

An *observation table* $(S,E,T)$ consists of:

- a nonempty finite set $S\subseteq\Sigma^*$ closed under prefixes: $xy\in S$ implies $x\in S$;
- a nonempty finite set $E\subseteq\Sigma^*$ closed under suffixes: $xy\in E$ implies $y\in E$;
- a function $T:(S\cup S\Sigma)E\to\{0,1\}$.

Here $x,y$ range over all words, including $\varepsilon$, and both $S$ and $E$ contain
$\varepsilon$. When the table records observations
of a regular language $U\subseteq\Sigma^*$, the value $T(w)$ for each word $w$ in its domain
is $1$ for $w\in U$ and $0$ for $w\notin U$.

## Depends on

- [Prefix-closed language](../../../program-logics-and-verification/testing-and-runtime-verification/supervisory-control-of-discrete-event-systems/is-prefix-closed.md)
- [Regular languages](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Sources

- D. Angluin, *Learning regular sets from queries and counterexamples*, Information and Computation 75(2) (1987), 87–106, §2.1, pp. 90–91. <https://doi.org/10.1016/0890-5401(87)90052-6>
