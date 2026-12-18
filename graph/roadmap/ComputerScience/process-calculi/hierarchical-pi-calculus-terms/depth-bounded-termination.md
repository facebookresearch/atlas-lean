# Termination on depth-bounded π-terms is decidable

There is an algorithm with the following guarantee. Its input is the finite syntax tree of a plain monadic π-term $P$ from §2.1 of D'Osualdo and Ong. Choices and replication bodies are nonempty sums of prefixed terms. Free channels have natural number identifiers and bound occurrences index their enclosing binders. Whenever $P$ is depth-bounded, the algorithm halts and answers yes exactly when an infinite reduction sequence starts at $P$, that is, when $P$ does not terminate.

Depth-boundedness is a promise on the input. No numerical depth bound is supplied, and the algorithm need not give an answer outside the promise.

## Depends on

- [Plain π-terms](term.md)
- [Annotated π-terms](proc.md)
- [Channel name in the π-calculus](../calculus/the-calculus-syntax-substitution-structural-cong/name.md)
- [Guarded choices](choice.md)
- [Prefixes](prefix.md)
- [Reduction](reduces.md)
- [Termination of a plain π-term](termination-of-plain-pi-terms.md)
- [Depth-bounded terms](depth-bounded.md)

## Proof depends on

- [Structural congruence](cong.md)
- [A finite reachability tree test for infinite runs](finite-reachability-tree-test.md)

## Expansion

Use guarded replication and the standalone silent step $\tau.R\to R$ of Definition 2, not a rule selecting a silent summand from a larger choice. Unfolding a replication is structural congruence, not a reduction. Meyer's defining equations for process identifiers do not give this instantiation directly.

- Compute a finite list representing exactly the one-step successor classes modulo structural congruence, including communications using replicated guards and standalone silent steps.
- Define embedding on those classes, decide it and prove that it is a well-quasi-order on the classes reachable from each depth-bounded input.
- Prove one-step compatibility: a larger class can match each reduction of a smaller class in one step to a class above the smaller successor.
- Prove both projection of infinite reductions to quotient runs and lifting of infinite quotient runs from the given input. Apply the finite tree test only after these steps.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, pp. 5–8 (syntax and reduction), and §2.3, Definition 4, p. 9, the paragraph on embedding, p. 10, and Theorem 1, p. 11 (promise and decision problem, credited there to Meyer).
- Roland Meyer, [On Boundedness in Depth in the π-Calculus](https://opendl.ifip-tc6.org/db/conf/ifipTCS/ifipTCS2008/Meyer08.pdf), IFIP TCS 2008, §2, pp. 478–480 (syntax with recursive equations), and §§4.2–4.3, pp. 487–488 (Theorem 2, Proposition 3 and Corollary 2, the method for that syntax).
