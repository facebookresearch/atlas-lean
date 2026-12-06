# Decode

Decode an encoded hypergrammar `(qs, n, s, rs)` to a hypergrammar over `ℕ`:
it has `qs.length` variables, variable `j` takes the quantifier given by entry
`j` of `qs` (`true` for `∃`), its nonterminals are all of `ℕ`, its start symbol
is `s`, and its rules are the finite set of the rules of `rs` decoded by
`decodeRule qs.length`. The declared number of nonterminals `n` is not used:
`WellFormed` checks the bounds, not `decode`.
