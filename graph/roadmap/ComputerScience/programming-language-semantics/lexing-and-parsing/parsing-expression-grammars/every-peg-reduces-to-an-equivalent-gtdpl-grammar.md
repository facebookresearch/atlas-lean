# Every parsing expression grammar reduces to an equivalent GTDPL grammar

Let $G = (V_N, V_T, R, e_S)$ be a [parsing expression grammar](parsing-expression-grammars.md). Then there is a [GTDPL grammar](gtdpl-grammars.md) $G' = (V_N', V_T, R', S)$ equivalent to $G$: it recognizes the same language, $L(G') = L(G)$.

## Depends on

- [Parsing expression grammars](parsing-expression-grammars.md)
- [GTDPL grammars](gtdpl-grammars.md)
- [Language of a parsing expression grammar](../../parsing-expression-languages/language.md)

## Proof depends on

None.

## Proof outline

The construction adds the definitions $S \leftarrow e_S$, $E \leftarrow \varepsilon$ and $F \leftarrow f$ for new nonterminals $S$, $E$ and $F$, and then rewrites each definition that does not have one of the four GTDPL forms, using new nonterminals $B$ and $C$ for subexpressions:

- $A \leftarrow B$ becomes $A \leftarrow B[E, F]$;
- $A \leftarrow e_1 e_2$ becomes $A \leftarrow B[C, F]$, with $B \leftarrow e_1$ and $C \leftarrow e_2$;
- $A \leftarrow e_1 / e_2$ becomes $A \leftarrow B[E, C]$, with $B \leftarrow e_1$ and $C \leftarrow e_2$;
- $A \leftarrow e^*$ becomes $A \leftarrow B[A, E]$, with $B \leftarrow e$;
- $A \leftarrow\, !e$ becomes $A \leftarrow B[F, E]$, with $B \leftarrow e$.

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>: Section 4.4, the theorem that any PEG can be reduced to an equivalent GTDPL grammar, and its proof with the five rewriting rules; Section 3.4, the definition of equivalent PEGs as PEGs that recognize the same language.
