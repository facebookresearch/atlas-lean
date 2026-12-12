# The PCP error language when no solution exists

Fix $i\geq1$. If the Post correspondence instance $P$ has no solution, its error language is the entire language $L(\Gamma^*\,\#\,r_i\,\#\,\Gamma^*)$. Here $\Gamma$ is the tile alphabet together with its markers and delimiter, and $r_i$ is the level-$F_i$ witness. The displayed expression belongs to $F_i$.

## Proof sketch

The error language omits just the encodings of solutions from the words with the prescribed middle. When $P$ has no solution, there are no encodings to omit. The two exterior stars use no bindings, and the witness is already in $F_i$.

## Remarks

The source's claims beyond the statement above. “The expression $\Delta$ has an equivalent expression in $F_i$ iff the given PCP instance has no solution.” (Praveen and Srivathsan, full version, Appendix A.3, Lemma A.2, p. 17.) Here $\Delta$ is the source's proposed [expression for the error language](rewb-pcp-error-language.md). The equivalence, unlike the no-solution case above, also makes a claim about every instance with a solution.

## Proof obligations for the converse

The appendix starts with a [solution encoding](rewb-pcp-encodings.md) with middle $u_{i,n}$. Changing the last datum on the right to a fresh one produces a non-encoding. The authors consider an [accepting run of the candidate expression](rewb-level-automata.md) on this word. If one transition reads the entire middle, the [mismatch lemma](rewb-mismatch-lemma.md) would let it accept a middle outside $L(r_i)$. Otherwise, the transition reading the last letter sees no part of the left side. The source argues that restoring the last datum then gives an automorphic copy of the last factor, so the same run would accept the original solution encoding.

This argument needs $n$ to meet the mismatch lemma's bounds for all relevant subexpressions. It also needs to explain restoration under a compatible initial valuation for a candidate **with** free variables. The appendix carries out the argument assuming the candidate is closed. Neither obligation is a hypothesis of the no-solution statement above.

## Depends on

- [The Post correspondence problem](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [The error language and its prescribed middle](rewb-pcp-error-language.md)
- [Regular expressions with binding and nesting levels](regular-expressions-with-binding-and-levels.md)

## Proof depends on

- [Data-word encodings of solutions](rewb-pcp-encodings.md)
- [The witness belongs to level $F_i$](witness-in-level.md)

## Informally uses

- [Level automata and their accepting runs](rewb-level-automata.md)
- [The test word and its mismatches](rewb-mismatch-words.md)
- [The mismatch lemma used in the proposed converse](rewb-mismatch-lemma.md)

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, proof idea of Theorem 3.4, p. 117:7. The [full version](https://arxiv.org/abs/1603.00658v2), Appendix A.3, Lemma A.2, pp. 17–18, gives the expression with both delimiters and separates the two cases.
