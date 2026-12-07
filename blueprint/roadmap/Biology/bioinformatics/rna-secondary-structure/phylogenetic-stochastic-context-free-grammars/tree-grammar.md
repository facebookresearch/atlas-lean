# Tree grammar (algebraic dynamic programming)

A tree grammar over a signature has
nonterminals `V`, an axiom `start` and, for each nonterminal, a list of productions. A production
`v → f(σ₁, …, σₙ) with P` has the function symbol `f` at the root; each item `σᵢ` is a terminal
parser, a Boolean test of a word, where `f` takes a terminal argument, or a nonterminal where it
takes an answer argument; and the syntactic predicate `P` tests the pieces of the yield, the words
of the items in order. A tree is derived from `v` (`TreeGrammar.Derives`) when it is `f` applied to
words that the terminal parsers accept and to trees derived from the nonterminals, with `P` true on
the pieces. Each production has one function symbol at the root: a deeper tree pattern is written
with an auxiliary nonterminal for each inner node, and a production without a function symbol, such
as `block → strong`, by copies of the productions of its right-hand side.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, section "Search space".
