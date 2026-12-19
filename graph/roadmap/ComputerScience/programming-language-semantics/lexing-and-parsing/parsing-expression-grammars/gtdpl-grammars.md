# GTDPL grammars

A *GTDPL grammar* (Birman's generalized TS, named generalized TDPL by Aho and Ullman) is a [parsing expression grammar](parsing-expression-grammars.md) $G = (V_N, V_T, R, S)$ whose start expression $S$ is a nonterminal in $V_N$ and each of whose definitions has one of the following four forms:

1. $A \leftarrow \varepsilon$;
2. $A \leftarrow a$, where $a \in V_T$;
3. $A \leftarrow f$, where $f$ abbreviates $!\varepsilon$ (unconditional failure);
4. $A \leftarrow B[C, D]$, where $B, C, D \in V_N$ and $B[C, D]$ abbreviates the parsing expression $B\,C \,/\, !B\,D$.

A GTDPL grammar is interpreted by the interpretation of parsing expression grammars, with these abbreviations expanded.

## Depends on

- [Parsing expression grammars](parsing-expression-grammars.md)

## Proof depends on

None.

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>: Section 4.4, the definition of a GTDPL grammar as a restricted form of PEG with the four rule forms.
