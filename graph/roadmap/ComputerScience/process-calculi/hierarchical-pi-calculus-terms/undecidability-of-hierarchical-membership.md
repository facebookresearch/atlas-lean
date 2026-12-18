# Undecidability of hierarchical π-term membership

The only input is the finite syntax tree of a plain monadic π-term $P$ from §2.1 of D'Osualdo and Ong. Both a guarded choice and the body of a replication are nonempty sums of prefixed terms, possibly just one. The inactive process $0$ and free channels are allowed. In the [Channel name in the π-calculus](../calculus/the-calculus-syntax-substitution-structural-cong/name.md) representation, a free channel carries its natural number and each bound occurrence points to an enclosing input or restriction binder by its index, starting at zero for the nearest binder.

No algorithm halts on every such input and answers yes exactly when $P$ is hierarchical in the sense of D'Osualdo and Ong's Definition 7. The question is whether one can choose a finite forest $\mathcal T$ of base types, an initial annotated term whose erasure is $P$, and a consistent annotation of the reduction semantics so that every term reachable in the resulting annotated system, including its initial term, is $\mathcal T$-compatible. Neither the forest nor an annotation is given as input.

## Depends on

- [Plain π-terms](term.md)
- [Channel name in the π-calculus](../calculus/the-calculus-syntax-substitution-structural-cong/name.md)
- [Guarded choices](choice.md)
- [Prefixes](prefix.md)
- [A forest of base types](hierarchy.md)
- [Annotated π-terms](proc.md)
- [Type erasure](erase.md)
- [Reduction](reduces.md)
- [Consistent annotations](consistent-annotation.md)
- [Step](step.md)
- [`𝒯`-compatibility](tcompatible.md)
- [Hierarchical terms](hierarchical.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of termination for unrestricted π-terms](unrestricted-pi-termination.md)
- [Termination implies hierarchy for π-terms](terminating-terms-are-hierarchical.md)
- [Hierarchical terms of the pi-calculus](hierarchical-pi-calculus-terms.md)
- [Termination on depth-bounded π-terms is decidable](depth-bounded-termination.md)

## Expansion

Fix a computable encoding of the input terms, shared by the termination and membership problems, and give the reduction from termination to membership on that encoding.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, pp. 5–8 (grammar and binding), §2.3, Theorem 1, p. 11 (termination under a promise), and §3, Definitions 5–7, Theorem 3, Lemma 1 and Theorem 4 with its proof, pp. 11–13 (hierarchy, depth bound, terminating terms and membership).
