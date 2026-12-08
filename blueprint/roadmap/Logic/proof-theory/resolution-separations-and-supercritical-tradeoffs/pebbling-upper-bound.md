# Pebbling formulas have linear-size resolution refutations

Let `$G$` be a finite DAG with `$n \ge 1$` vertices and a unique sink in which every vertex has in-degree at most `$2$`. The pebbling formula `$\mathrm{Peb}_G$` has a resolution refutation of size `$O(n)$` and width at most `$3$`, and for every non-constant Boolean function `$f$` of arity `$\ell \ge 1$` the substituted formula `$\mathrm{Peb}_G[f]$`, formed by canonical CNF substitution into disjoint variable blocks, has a resolution refutation of size `$2^{O(\ell)}\, n$` and width `$O(\ell)$`.

Size counts all clause lines, including input clauses, in a general resolution derivation ending with the empty clause; earlier clauses may be reused, and width counts distinct literals. A resolution inference derives `$C \cup D$` from `$C \cup \{x\}$` and `$D \cup \{\neg x\}$`, where `$x \notin D$` and `$\neg x \notin C$`. More precisely, there exist positive integers `$A,K,W$`, independent of `$n,G,\ell,f$`, such that the original formula has a refutation with at most `$An$` lines and width at most `$3$`, and the substituted formula has a refutation with at most `$2^{K\ell}n$` lines and width at most `$W\ell$`; in each case both bounds hold for the same refutation.

## Expansion

Statement prerequisites:

- [Pebbling formulas of directed acyclic graphs](pebbling-formula.md)

## Sources

- E. Ben-Sasson, R. Impagliazzo, A. Wigderson, "Near optimal separation of tree-like and general resolution", Combinatorica 24 (2004) 585-603.
- J. Nordström, "Pebble games, proof complexity, and time-space trade-offs", Logical Methods in Computer Science 9 (2013).
