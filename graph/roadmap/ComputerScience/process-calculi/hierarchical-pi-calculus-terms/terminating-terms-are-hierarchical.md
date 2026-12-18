# Termination implies hierarchy for π-terms

Let $P$ be a plain π-term with no infinite reduction starting at $P$. Then $P$ is hierarchical in the sense of D'Osualdo and Ong's Definition 7: there is one finite forest of base types and a consistent annotation of the reduction semantics of $P$ for which every reachable annotated term, including the initial one, is compatible with the forest.

## Depends on

- [Plain π-terms](term.md)
- [Reduction](reduces.md)
- [Termination of a plain π-term](termination-of-plain-pi-terms.md)
- [A forest of base types](hierarchy.md)
- [Annotated π-terms](proc.md)
- [Consistent annotations](consistent-annotation.md)
- [Step](step.md)
- [`𝒯`-compatibility](tcompatible.md)
- [Hierarchical terms](hierarchical.md)

## Proof depends on

- [Structural congruence](cong.md)
- [König's lemma for finitely branching graphs](../../concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Expansion

Establish finite branching modulo structural congruence and finiteness of the resulting computation tree. Make the choice of names and their total order precise across transitions.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, Definitions 1 and 2, pp. 5–7 (congruence and reduction), and §3, Definitions 5–7, pp. 11–12 (annotation and hierarchy), Lemma 1 and its proof, p. 13 (implication, quotient tree and order on names).
