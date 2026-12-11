# Answers of a conjunctive query

For an admissible query over a relational schema,
answers are precisely the head tuples of consistent assignments into the whole database's
active domain, equivalently of maps on its terms that fix constants and preserve body facts.
Every answer has the head's length and entries in that active domain.

Constants and variables use the disjoint constructors of `Term`, each indexed by `ℕ`.
`hQ` requires a nonempty, schema-typed body and a variable-only head whose variables occur in
the body. The query arity is `Q.head.length`; the existential assignment includes the body-only
variables. Repeated head variables retain their positions. For Boolean queries (`Q.head = []`),
truth means `[] ∈ answers D Q`, the instance `t = []` of the characterization below.
Assignments are restricted only on variables of the query; term maps are restricted only on
terms of the query. No finiteness assumption is made on the whole database's active domain.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 12.1 and the semantics following Example 12.2 (pp. 93–94), and Theorem 13.2 (p. 102).
