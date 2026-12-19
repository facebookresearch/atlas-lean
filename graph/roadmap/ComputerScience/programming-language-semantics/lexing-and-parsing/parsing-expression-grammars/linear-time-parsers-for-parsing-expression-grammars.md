# Linear-time parsing of parsing expression grammars

For every [parsing expression grammar](parsing-expression-grammars.md) $G = (V_N, V_T, R, e_S)$ there is an algorithm that, on a unit-cost random-access machine, decides for each input $x \in V_T^*$ whether $x \in L(G)$ in time $O(|x|)$, the constant depending on $G$.

## Depends on

- [Parsing expression grammars](parsing-expression-grammars.md)
- [Language of a parsing expression grammar](../../parsing-expression-languages/language.md)

## Proof depends on

- [Every parsing expression grammar reduces to an equivalent GTDPL grammar](every-peg-reduces-to-an-equivalent-gtdpl-grammar.md)
- [Linear-time tabular parsing of GTDPL grammars](linear-time-tabular-parsing-of-gtdpl-grammars.md)

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>: Section 4.4.1, the corollary that a linear-time parser can be constructed for any PEG on a reasonable random-access memory machine, proved by reduction to GTDPL (Section 4.4) and tabular parsing.
