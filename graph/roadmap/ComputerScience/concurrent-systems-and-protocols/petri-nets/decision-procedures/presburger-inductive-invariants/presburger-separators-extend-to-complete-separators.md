# Presburger separators extend to complete Presburger separators

Let $\mathcal{V}$ be a [vector addition system](labelled-vector-addition-systems.md). Every Presburger [separator](separators-of-a-vector-addition-system.md) $(S_0, S_0')$ of $\mathcal{V}$ is included in a complete Presburger separator $(S, S')$.

## Depends on

- [Vector addition systems with labelled actions](labelled-vector-addition-systems.md)
- [Separators and inductive invariants of a vector addition system](separators-of-a-vector-addition-system.md)

## Proof depends on

- [Reachability sets from semilinear sets are Petri sets](reachability-sets-from-semilinear-sets-are-petri-sets.md)
- [Linearizations of disjoint pseudo-linear sets meet in lower dimension](linearizations-of-disjoint-pseudo-linear-sets-meet-in-lower-dimension.md)
- [Dimension of a set of rational vectors](dimension-of-a-set-of-rational-vectors.md)
- [Semilinear sets are the sets definable in Presburger arithmetic](../semilinear-sets-are-the-presburger-definable-sets.md)

## Proof outline

The proof is an induction on the [dimension](dimension-of-a-set-of-rational-vectors.md) of the domain: a Presburger separator whose domain $D_0$ is nonempty is included in a Presburger separator whose domain $D$ satisfies $\dim(D) < \dim(D_0)$ (Lemma 8.2). There $\mathrm{post}^*(S_0) \cap D_0$ is a finite union of pseudo-linear sets, with linearizations $L_1, \dots, L_k$, and $S' = S_0' \cup (D_0 \setminus \bigcup_j L_j)$; symmetrically, $D_0 \cap \mathrm{pre}^*(S')$ is a finite union of pseudo-linear sets with linearizations $L_1', \dots, L_{k'}'$, and $S = S_0 \cup (D_0 \setminus \bigcup_{j'} L_{j'}')$; the new domain is $D_0 \cap \bigcup_{j, j'} (L_j \cap L_{j'}')$.

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Lemma 8.2 and Theorem 8.3, with their proofs, pp. 19–20.
