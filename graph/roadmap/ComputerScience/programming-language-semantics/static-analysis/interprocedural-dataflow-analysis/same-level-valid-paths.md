# Same-level valid paths

Let $m$ and $n$ be nodes of a [supergraph](supergraphs-and-valid-paths.md) and let $q$ be a path from $m$ to $n$, possibly empty. The path $q$ is *same-level valid* if and only if $m$ and $n$ belong to the same procedure and the [parenthesis word](valid-paths-and-ivp.md#parenthesis-words) read along $q$ is [matched](valid-paths-and-ivp.md#matched-and-valid-words).

## Sources

- T. Reps, S. Horwitz and M. Sagiv, "Precise interprocedural dataflow analysis via graph reachability", *Conference Record of the 22nd ACM Symposium on Principles of Programming Languages (POPL 1995)*: Section 2, Definition 2.3 (not read; unverified).
