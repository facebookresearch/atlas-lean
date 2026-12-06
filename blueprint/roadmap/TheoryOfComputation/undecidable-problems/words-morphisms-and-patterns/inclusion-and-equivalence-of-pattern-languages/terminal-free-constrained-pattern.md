# Terminal Free Constrained Pattern

A terminal-free pattern with regular constraints as input: a nonempty word of variables over `ℕ`
paired with a list of constraints, each a variable with an encoded DFA; a variable absent from the
list is unconstrained (all words), and the first entry for a repeated variable wins. The word is
evaluated as a pattern by embedding each variable with `Sum.inr`. The source's terminal
alphabet is nonempty and finite; here `T` is any type.

## Sources

- D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern languages with regular constraints is undecidable", Theoretical Computer Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1).
