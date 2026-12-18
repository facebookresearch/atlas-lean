# Annotation lifting for terminating π-terms

The role of Lemma 1 in D'Osualdo and Ong's membership argument is to supply a hierarchy for a terminating plain π-term $P$. The issue is to lift its reductions from one initial annotation of $P$, keeping all the annotated states reached in this way compatible with a single finite forest of base types.

## Depends on

- [Plain π-terms](term.md)
- [Reduction](reduces.md)
- [Termination of a plain π-term](termination-of-plain-pi-terms.md)
- [A forest of base types](hierarchy.md)
- [Annotated π-terms](proc.md)
- [Type erasure](erase.md)
- [Re-annotation of active restrictions](reannot.md)
- [`𝒯`-compatibility](tcompatible.md)

## Proof depends on

- [Structural congruence](cong.md)
- [König's lemma for finitely branching graphs](../../concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Expansion

Specify an initial annotation $A_0$ erasing to $P$ and choices on the states reachable from $A_0$ by those choices. For each such $A$ and each plain reduction $\operatorname{erase}(A)\to Q$, require an annotated step $A\to B$ with $\operatorname{erase}(B)=Q$. Prove that the choices preserve the labels of surviving active restrictions and that they respect folding as well as unfolding guarded replication. In §3 the choice function of a consistent annotation takes an annotation of the source term of each transition, while the proof of Lemma 1 builds annotations only along the reachable terms: fix which annotations the choice function must accept before this lifting is used as a witness for Definition 7.

Establish finite branching modulo structural congruence and finiteness of the computation tree for terminating inputs. Construct a finite order of labels and verify compatibility at every reached state, including $A_0$.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, Definitions 1 and 2, pp. 5–7 (congruence and reduction), and §3, Definitions 5–7, pp. 11–12 (annotation and hierarchy), Lemma 1 and its proof, p. 13 (implication, quotient tree and order on names).
