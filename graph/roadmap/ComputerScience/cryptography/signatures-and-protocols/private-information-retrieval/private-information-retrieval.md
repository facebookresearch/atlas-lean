# Coalition privacy and the indexed model of private information retrieval, as a statement

Perfect `t`-privacy is equivalent to
index independence of the joint law of every `t`-tuple of queries, allowing repeated
servers. Ordinary perfect privacy is exactly `1`-privacy. Every uniform one-round
scheme embeds into the indexed model with unchanged coins, queries and retained state,
deterministic answers, reconstruction, correctness, perfect and statistical privacy
(including every coalition threshold), and communication.

Databases are replicated: every answer function receives the same `x : Fin n → β`.
Perfect correctness and the privacy refinements are the predicates above. The statistical
parameter is nonnegative, and alphabets used for communication are finite and nonempty.

The model follows Chor, Goldreich, Kushilevitz and Sudan, Definition 1 and Section 2.2,
which use a binary database, uniform coins and `t`-privacy for tuples of servers with
`t < k`, where `k` is the number of servers.

## Sources

- B. Chor, O. Goldreich, E. Kushilevitz, and M. Sudan, *Private Information Retrieval*, Journal of the ACM, 1998.
