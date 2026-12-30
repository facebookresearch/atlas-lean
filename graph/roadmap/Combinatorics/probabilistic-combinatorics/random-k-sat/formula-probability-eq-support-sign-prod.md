# Support-then-signs law of a random proper-clause formula

If `k ≤ n`, then for every
event on ordered `m`-tuples of proper `k`-clauses on `n` variables, its counting probability is
the sum, over the `m`-tuples of signed supports whose clauses, decoded by `clauseEquiv n k`, form
a formula in the event, of the product over the `m` clauses of `1 / C(n, k)` for the support and
`1 / 2` for each of its signs.

## Sources

- OpenAI, [FixedClauseThreshold.lean, lines 5–8](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FixedClauseThreshold.lean#L5-L8): proper clauses choose distinct variables uniformly with independent fair signs, and formulas are independent uniform clause draws with replacement.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
