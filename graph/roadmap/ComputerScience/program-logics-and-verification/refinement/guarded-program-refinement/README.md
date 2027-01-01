# Predicate transformers and guarded-program refinement

A whole-state specification fixes a precondition and a required set of final states. Refining it by a guarded program asks for total correctness, not just correctness when the program terminates.

- [Monotone predicate transformers](monotone-predicate-transformers.md)
- [Sequential application of monotone predicate transformers](sequential-application-of-monotone-predicate-transformers.md)
- [Pointwise demonic and angelic choices](pointwise-demonic-and-angelic-choices.md)
- [Whole-state specification statements](whole-state-specifications.md)
- [Refinement of guarded programs](guarded-program-order.md)
- [Specification refinement and total correctness](specification-refinement-and-total-correctness.md)

The distinction between programs and specifications matters for an impossible postcondition.
A specification $[P,\varnothing]$ with $P\ne\varnothing$ is miraculous, whereas Dijkstra's programs obey the law of the excluded miracle.

## Related topics

For sequential composition in the guarded-command language, see [Weakest preconditions of guarded commands](../../hoare-style-program-logics-and-verification-conditions/hoare-logic-metatheory/guarded-commands-and-weakest-preconditions/weakest-preconditions-of-guarded-commands.md).

For IMP with big-step semantics, see [Weakest precondition for total correctness](../../hoare-style-program-logics-and-verification-conditions/hoare-logic/wp.md) and [Validity of total-correctness Hoare triples](../../hoare-style-program-logics-and-verification-conditions/hoare-logic/tvalid.md).

## Sources

- C. Morgan, [*Programming from Specifications*](https://www.cs.ox.ac.uk/publications/books/PfS/), second edition, 1998 web text, §1.7, Definition 1.4, p. 10, and §§23.2, 23.3.2–23.3.3 and 23.3.6, pp. 250–252 and 254, for specifications, refinement and feasibility. [About the web edition](https://www.cs.ox.ac.uk/publications/books/PfS/PfS-i.html) relates it to the printed second edition, Prentice Hall, 1994 (not read; unverified).
- C. Morgan, *The specification statement*, *ACM Transactions on Programming Languages and Systems* 10(3), 1988, pp. 403–419 (not read; unverified); read in the reprint in C. Morgan, K. Robinson and P. Gardiner, [*On the Refinement Calculus*](http://www.cs.ox.ac.uk/files/3391/PRG70.pdf), Technical Monograph PRG-70, Oxford University Computing Laboratory, 1988, §2.1, Definition 1, p. 10, §3, Definition 6, p. 13, §4, Theorem 3, pp. 15–17, and §6, p. 20, for specification statements, refinement, its link with total correctness and miracles.
- E. W. Dijkstra, *Guarded commands, non-determinacy and formal derivation of programs*, [author's manuscript EWD472](https://www.cs.utexas.edu/~EWD/ewd04xx/EWD472.PDF), §3.1, manuscript p. 4, property 1 (excluded miracle). Journal edition, *Communications of the ACM* 18(8), 1975, pp. 453–457 (not read; unverified).
- Further reference: R.-J. Back and J. von Wright, *Refinement Calculus: A Systematic Introduction*, Springer, 1998 (not read; unverified).
