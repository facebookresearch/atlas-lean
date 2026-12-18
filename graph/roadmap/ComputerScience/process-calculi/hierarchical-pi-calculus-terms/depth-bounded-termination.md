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

Define term embedding on the reachable states modulo structural congruence. For the guarded replication syntax, establish effective enumeration of successor classes, decidability of embedding, its one-step simulation property and the well-quasi-order property on the reachable classes of each depth-bounded input. Relate infinite runs in the quotient to reductions of the input term. Meyer's process identifiers and defining equations are not the guarded replication syntax.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, pp. 5–8 (syntax and reduction), and §2.3, Definition 4, p. 9, the paragraph on embedding, p. 10, and Theorem 1, p. 11 (promise and decision problem, credited there to Meyer).
- Roland Meyer, [On Boundedness in Depth in the π-Calculus](https://opendl.ifip-tc6.org/db/conf/ifipTCS/ifipTCS2008/Meyer08.pdf), IFIP TCS 2008, §2, pp. 478–480 (syntax with recursive equations), and §§4.2–4.3, pp. 487–488 (Theorem 2, Proposition 3 and Corollary 2, the method for that syntax).
