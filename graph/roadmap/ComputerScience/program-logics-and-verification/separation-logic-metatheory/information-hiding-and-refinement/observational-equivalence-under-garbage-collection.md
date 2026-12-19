# Observational equivalence under garbage collection

In a memory-safe imperative language without pointer arithmetic or unbounded-memory exhaustion, interleaving arbitrary sound garbage-collection transitions forms a bisimulation with non-collecting execution on reachable heaps and preserves both contextual equivalence and validity of intuitionistic separation-logic triples.

Let $\to$ denote mutator execution steps without reclamation and $\to_{\mathrm{gc}} = (\to \cup \rightsquigarrow_{\mathrm{gc}})$ denote execution interleaved with arbitrary garbage-collection steps satisfying $\mathrm{reach}(s, h) \subseteq h' \subseteq h$. Assume that the address space is infinite and that pointer values are opaque (supporting only dereference, update, and equality comparison, with no address arithmetic). Define $(s_1, h_1) \approx (s_2, h_2)$ if $s_1 = s_2$ and $\mathrm{reach}(s_1, h_1) = \mathrm{reach}(s_2, h_2)$ up to consistent renaming of fresh locations. Then:

1. $\approx$ is a weak bisimulation between $\to$ and $\to_{\mathrm{gc}}$;
2. for every intuitionistic assertion pair $(P, Q)$ whose truth depends only on reachable structure, $\{P\}\, C\, \{Q\}$ holds under $\to$ if and only if it holds under $\to_{\mathrm{gc}}$.

Thus program proofs in intuitionistic separation logic remain valid regardless of when or how aggressively a sound tracing collector reclaims unreachable cells.

## Depends on

- [Program logic with garbage collection](program-logic-with-garbage-collection.md)

## Proof depends on

- [Program logic with garbage collection](program-logic-with-garbage-collection.md)

## Sources

- A. McCreight, Z. Shao, C. Lin and L. Li, "A General Framework for Certifying Garbage Collectors and Their Mutators", *Proceedings of PLDI 2007*, ACM, 2007, pp. 468–479, [DOI 10.1145/1250734.1250788](https://doi.org/10.1145/1250734.1250788), Section 5.
