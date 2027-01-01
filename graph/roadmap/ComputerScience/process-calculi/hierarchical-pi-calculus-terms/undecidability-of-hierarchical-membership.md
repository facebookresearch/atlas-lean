# Membership in the hierarchical fragment of the π-calculus is undecidable

No algorithm halts on every plain monadic π-term $P$ from §2.1 of D'Osualdo and Ong and correctly decides whether $P$ is hierarchical, as Definition 7 defines it ([Hierarchical terms](hierarchical.md)); this is their Theorem 4.

The only input is the finite syntax tree of $P$. Both a guarded choice and the body of a replication are nonempty sums of prefixed terms, possibly just one. The inactive process $0$ and free channels are allowed. In the [Channel name in the π-calculus](../calculus/the-calculus-syntax-substitution-structural-cong/name.md) representation, a free channel carries its natural number and each bound occurrence points to an enclosing input or restriction binder by its index, starting at zero for the nearest binder. Neither a forest of base types nor an annotation is given as input.

## Depends on

- [Plain π-terms](term.md)
- [Channel name in the π-calculus](../calculus/the-calculus-syntax-substitution-structural-cong/name.md)
- [Guarded choices](choice.md)
- [Prefixes](prefix.md)
- [A forest of base types](hierarchy.md)
- [Annotated π-terms](proc.md)
- [Type erasure](erase.md)
- [Reduction](reduces.md)
- [`𝒯`-compatibility](tcompatible.md)
- [Hierarchical terms](hierarchical.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Termination of a plain π-term](termination-of-plain-pi-terms.md): use the same reduction relation up to structural congruence in both termination problems.
- [Undecidability of termination for unrestricted π-terms](unrestricted-pi-termination.md): the input is the same finite syntax tree as for membership.
- [Terminating π-terms are hierarchical](hierarchy-from-termination.md): by contraposition, a negative membership answer rules out termination.
- [Hierarchical terms of the pi-calculus](hierarchical-pi-calculus-terms.md): Theorem 3 gives the depth bound for a positive answer, using the same consistent annotations as in Definition 7.
- [Depth-bounded terms](depth-bounded.md)
- [Termination on depth-bounded π-terms is decidable](depth-bounded-termination.md): only the positive branch needs this procedure, whose yes answer means an infinite run exists.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, pp. 5–8 (grammar and binding), §2.3, Theorem 1, p. 11 (termination under a promise), and §3, Definitions 5–7, Theorem 3, Lemma 1 and Theorem 4 with its proof, pp. 11–13 (hierarchy, depth bound, terminating terms and membership).
