# Linear-time tabular parsing of GTDPL grammars

For every [GTDPL grammar](gtdpl-grammars.md) $G = (V_N, V_T, R, S)$ there is an algorithm that, on a unit-cost random-access machine, decides for each input $x \in V_T^*$ whether $x \in L(G)$ in time $O(|x|)$, the constant depending on $G$. This is the special case, for GTDPL grammars, of Ford's corollary that every parsing expression grammar has such an algorithm.

## Depends on

- [GTDPL grammars](gtdpl-grammars.md)

## Proof depends on

None.

## Expansion

This page needs a source check before it is ready. Ford's corollary uses the tabular parsing technique of Aho and Ullman for GTDPL without restating it. Two sources still have to be checked: A. V. Aho and J. D. Ullman, *The Theory of Parsing, Translation and Compiling*, Vol. I: *Parsing* (Prentice-Hall, 1972); and A. Birman and J. D. Ullman, "Parsing algorithms with backtrack", *Information and Control* 23 (1973), 1–34, [doi:10.1016/S0019-9958(73)90851-6](https://doi.org/10.1016/S0019-9958(73)90851-6), whose conference version appeared at the 11th Annual Symposium on Switching and Automata Theory (1970), [doi:10.1109/SWAT.1970.18](https://doi.org/10.1109/SWAT.1970.18). The technique tabulates, for each nonterminal and each input position, the result of applying the nonterminal at that position. A good expansion states the tabular theorem as those sources give it. It should say in particular what the tabulated parser returns at a nonterminal and position where the grammar does not handle the input, as for a nonterminal defined by $A \leftarrow A[E, F]$, so that the algorithm decides membership in $L(G)$ for every GTDPL grammar and not only for complete ones.

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>: Section 4.4.1, the proof of the corollary, which reduces a PEG to a GTDPL grammar and then uses the tabular parsing technique described by Aho and Ullman.
