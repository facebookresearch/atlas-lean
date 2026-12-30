# Call-stack discipline from main

In a [supergraph](supergraphs-and-valid-paths.md), let $s_{\mathrm{main}}$ be the start node of the main procedure, let $n$ be any node, and let $q$ belong to [$\mathrm{IVP}(s_{\mathrm{main}}, n)$](valid-paths-and-ivp.md). The parenthesis word of $q$ can be read from the empty stack, with an opening symbol pushing its call index and a closing symbol popping only a matching index at the top.

An interprocedural return therefore goes to the return-site node of the most recent outstanding call. There is no requirement that the final stack be empty.

## Sources

- T. Reps, S. Horwitz and M. Sagiv, "Precise interprocedural dataflow analysis via graph reachability", *Conference Record of the 22nd ACM Symposium on Principles of Programming Languages (POPL 1995)*: Section 2, Definition 2.3 and the following discussion (not read; unverified).
