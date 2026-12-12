# Linear-time tabular parsing of GTDPL grammars

For every [GTDPL grammar](gtdpl-grammars.md) there is a parser that runs in time linear in the length of the input on a random-access machine.

## Depends on

- [GTDPL grammars](gtdpl-grammars.md)

## Proof depends on

None.

## Expansion

This page needs a source check before it is ready. Ford's corollary uses the tabular parsing technique of Aho and Ullman (*The Theory of Parsing, Translation and Compiling*, Vol. I, 1972) for GTDPL without restating it; that book and Birman and Ullman's paper on parsing algorithms with backtrack still have to be checked. The technique tabulates, for each nonterminal and each input position, the result of applying the nonterminal at that position. A good expansion states the tabular theorem as those sources give it. It should say in particular what the tabulated parser returns at a nonterminal and position where the grammar does not handle the input, as for a nonterminal defined by $A \leftarrow A[E, F]$, so that the parser decides membership in $L(G)$ for every GTDPL grammar and not only for complete ones.

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>: Section 4.4.1, the proof of the corollary, which reduces a PEG to a GTDPL grammar and then uses the tabular parsing technique described by Aho and Ullman.
