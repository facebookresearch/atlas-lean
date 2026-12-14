# Flapan's topological chirality theorem for molecular Möbius ladders

For odd $n\ge3$, every spatial embedding of the Möbius ladder $M_n$ is topologically chiral when its loop must be carried to itself, while for even $n\ge4$ some embedding is topologically achiral; this explains the chirality of Walba's molecular Möbius ladder.

For $n\ge3$ the *Möbius ladder* $M_n$ is the graph consisting of a cycle $\kappa=v_1v_2\cdots v_{2n}v_1$ of length $2n$, the *loop*, together with $n$ *rungs* $v_iv_{i+n}$, $1\le i\le n$; thus $M_3\cong K_{3,3}$. Let $f:M_n\to S^3$ be a tame embedding (embeddings in $\mathbb R^3$ are included via $\mathbb R^3\subset S^3$). Call $f(M_n)$ *topologically achiral with loop preserved* if some orientation-reversing homeomorphism $h$ of $S^3$ satisfies $h(f(M_n))=f(M_n)$ and $h(f(\kappa))=f(\kappa)$, and *topologically chiral with loop preserved* otherwise. This is the chirality notion of [Simon's theorem](simon-topological-chirality-of-molecular-graphs.md) with the vertex labels replaced by the chemically meaningful requirement that the loop of atoms not be exchanged with rungs; [linking numbers](../../../Topology/knot-theory/spatial-graph-embeddings/linking-number.md) of cycles of the ladder are the invariants the proof uses.

**Theorem.**

1. If $n\ge3$ is odd, every tame embedding of $M_n$ in $S^3$ is topologically chiral with loop preserved.
2. If $n\ge4$ is even, there is a tame embedding of $M_n$ in $S^3$ that is topologically achiral with loop preserved.

In particular a molecular Möbius ladder with three rungs, in which the loop is chemically distinguishable from the rungs, is topologically chiral in every conformation, flexible or not.

## Context

Research-level topology motivated by synthetic chemistry. Walba, Richards and Haltiwanger's synthesis of a molecular Möbius ladder with three rungs motivated the question; Flapan's theorem settles it for every number of rungs, separating odd from even, and is a model case of topological stereochemistry.

## Depends on

None.

## Proof depends on

- [Linking number of two disjoint oriented closed curves](../../../Topology/knot-theory/spatial-graph-embeddings/linking-number.md)

## Expansion

(1) Suppose $h$ exists. Flapan shows that one may then find an orientation-reversing homeomorphism of finite order preserving an embedding of $M_n$ in the same situation, describes the fixed-point set of the orientation-reversing involutions that arise by Smith theory (two points or a $2$-sphere), and analyses the automorphism it induces on the ladder: it preserves the loop, hence acts on the $n$ rungs as an element of a dihedral group, and when $n$ is odd every such action is incompatible with reversing orientation, by a parity argument on linking numbers of the cycles formed by the loop and pairs of rungs. (2) For even $n$ an explicit symmetric embedding admitting an orientation-reversing homeomorphism of $S^3$ that preserves the loop is exhibited.

## Sources

- Erica Flapan, *Symmetries of Möbius ladders*, Mathematische Annalen 283 (1989), no. 2, 271–283. <https://doi.org/10.1007/bf01446435>
- David M. Walba, Rodney M. Richards and R. Curtis Haltiwanger, *Total synthesis of the first molecular Möbius strip*, Journal of the American Chemical Society 104 (1982), no. 11, 3219–3221. <https://doi.org/10.1021/ja00375a051>
- Erica Flapan, *When Topology Meets Chemistry*, Cambridge University Press, 2000, Ch. 3 (*Möbius Ladders and Related Molecular Graphs*, pp. 69–109). <https://doi.org/10.1017/cbo9780511626272>
