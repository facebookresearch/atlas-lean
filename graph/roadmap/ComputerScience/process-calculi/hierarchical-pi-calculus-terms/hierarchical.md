# Hierarchical terms

**Hierarchical terms** (D'Osualdo and Ong, Definition 7). A plain π-term $P$ is *hierarchical* if there are a finite forest $(\mathcal T, \prec)$ of base types, an annotated term $A_0$ whose erasure is $P$, and a consistent annotation of the semantics such that every annotated term reachable from $A_0$ is $\mathcal T$-compatible.

A *consistent annotation* of a transition $Q \to Q'$ of plain terms is a choice function that, given an annotation $A$ of $Q$, returns an annotation $A'$ of $Q'$ with $A \to A'$; the labels of active restrictions are kept, and newly activated restrictions get some label. A consistent annotation of the semantics gives one for every transition. As in the source, terms and transitions are taken up to structural congruence (Definition 2). The annotated terms reachable from $A_0$ are $A_0$ and the terms obtained from it by finitely many chosen transitions.

## Depends on

- [Plain π-terms](term.md)
- [Annotated π-terms](proc.md)
- [Type erasure](erase.md)
- [Structural congruence](cong.md)
- [Reduction](reduces.md)
- [A forest of base types](hierarchy.md)
- [`𝒯`-compatibility](tcompatible.md)

## Proof depends on

None.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, Definitions 1 and 2, pp. 5–7 (congruence and transitions up to congruence), and §3, Definitions 5–7, pp. 11–12 (annotated terms, $\mathcal T$-compatibility, consistent annotations and hierarchical terms).
