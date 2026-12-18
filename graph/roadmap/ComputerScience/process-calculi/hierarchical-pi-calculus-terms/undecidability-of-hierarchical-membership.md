# The termination reduction for hierarchical π-term membership

The target of D'Osualdo and Ong's Theorem 4 is undecidability of membership in the hierarchical fragment. The only input is the finite syntax tree of a plain monadic π-term $P$ from §2.1. Both a guarded choice and the body of a replication are nonempty sums of prefixed terms, possibly just one. The inactive process $0$ and free channels are allowed. In the [Channel name in the π-calculus](../calculus/the-calculus-syntax-substitution-structural-cong/name.md) representation, a free channel carries its natural number and each bound occurrence points to an enclosing input or restriction binder by its index, starting at zero for the nearest binder.

The membership question in Definition 7 asks whether there are a finite forest $\mathcal T$ of base types and a consistent annotation of the semantics of $P$ for which every reachable annotated term is $\mathcal T$-compatible. This includes the initial term, whose erasure must be $P$. Neither the forest nor an annotation is given as input. In §3, a consistent annotation of a transition $P\to Q$ is a choice function that, given an annotation of $P$, returns an annotation of $Q$ to which it reduces; the labels of active restrictions are preserved.

## Depends on

- [Plain π-terms](term.md)
- [Channel name in the π-calculus](../calculus/the-calculus-syntax-substitution-structural-cong/name.md)
- [Guarded choices](choice.md)
- [Prefixes](prefix.md)
- [A forest of base types](hierarchy.md)
- [Annotated π-terms](proc.md)
- [Type erasure](erase.md)
- [Reduction](reduces.md)
- [Re-annotation of active restrictions](reannot.md)
- [Consistent annotations](consistent-annotation.md)
- [Step](step.md)
- [`𝒯`-compatibility](tcompatible.md)
- [Hierarchical terms](hierarchical.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of termination for unrestricted π-terms](unrestricted-pi-termination.md)
- [Annotation lifting for terminating π-terms](terminating-terms-are-hierarchical.md)
- [Depth-bounded terms](depth-bounded.md)
- [Termination on depth-bounded π-terms is decidable](depth-bounded-termination.md)

## Expansion

Fix the domain of the annotation choices in the membership predicate. Before using Lemma 1 by contraposition, prove that the reachable-state lifting for terminating inputs supplies exactly the witness required by that predicate. For the same predicate prove the depth bound of Theorem 3 by lifting every finite reduction sequence.

Use a common computable encoding for the three decision problems. Establish both termination prerequisites for the same reduction semantics before applying the reduction, with the depth-bounded procedure used only on inputs satisfying its promise.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, pp. 5–8 (grammar and binding), §2.3, Theorem 1, p. 11 (termination under a promise), and §3, Definitions 5–7, Theorem 3, Lemma 1 and Theorem 4 with its proof, pp. 11–13 (hierarchy, depth bound, terminating terms and membership).
