# Parameterized verification of oblivious robots on a ring is undecidable

Protocols for a fixed number of oblivious mobile robots on rings of unknown size can be written as Presburger formulas over each robot's view of the distances to the others. Whether some ring size and starting configuration lead to a bad configuration is undecidable under the asynchronous scheduler, and the paper's reachability variant is undecidable under all three schedulers.

**Setting (Sangnier, Sznajder, Potop-Butucaru and Tixeuil).** Fix a number $k > 0$ of robots. On a ring of size $n \ge k$ with positions $0, \dots, n-1$ numbered clockwise, a *$(k, n)$-configuration* gives each robot's position. The *view* of a robot lists the clockwise distances between successive robots starting from its next occupied neighbor, a tuple $(d_1, \dots, d_k)$ with $d_1 \ne 0$ and $\sum d_i = n$, where robots at the same position give distances $0$, written at the end. The view in the opposite direction is $(d_j, \dots, d_1, d_k, \dots, d_{j+1})$ for $j$ the greatest index with $d_j \ne 0$: the prefix through the last nonzero entry is reversed and the trailing zeros stay at the end (for example $(3, 4, 1, 2, 0)$ becomes $(2, 1, 4, 3, 0)$; Section 2.1.2). A *protocol* is a quantifier-free Presburger formula $\phi(x_1, \dots, x_k)$ such that whenever a view satisfies $\phi$ and differs from its opposite view, the opposite view does not satisfy $\phi$ (Definition 1): a robot moves one step clockwise if its clockwise view satisfies $\phi$, one step counterclockwise if its counterclockwise view does, either way if both views coincide and satisfy $\phi$, and stays otherwise. In the *synchronous* mode all robots act at once; in the *semi-synchronous* mode an arbitrary subset does; in the *asynchronous* mode each robot starts ready to look and alternates between looking and moving: in one step one robot either looks (records its current clockwise view) if its last action was a move or it has not acted yet, or moves according to the view it recorded at its last look (Sections 2.2.3 and 2.2.4). Ring sizes and configurations are specified by quantifier-free Presburger formulas $\mathtt{Ring}(y)$, $\mathtt{Bad}(x_1, \dots, x_k)$ and $\mathtt{Goal}(x_1, \dots, x_k)$. For a mode $m$, the problem $\mathrm{SAFETY}_m$ asks whether there are a size $n$ satisfying $\mathtt{Ring}$ and a configuration outside $\mathtt{Bad}$ from which a configuration in $\mathtt{Bad}$ is reachable; $\mathrm{REACHABILITY}_m$ asks whether there are a size $n$ satisfying $\mathtt{Ring}$ and a configuration from which no configuration in $\mathtt{Goal}$ is reachable.

**Theorem (Sangnier, Sznajder, Potop-Butucaru and Tixeuil).**

1. For some fixed number of robots ($k = 42$ in the source's proof), $\mathrm{SAFETY}$ in the asynchronous mode is undecidable (Theorem 2).
2. For some fixed number of robots, $\mathrm{REACHABILITY}$ is undecidable in each of the synchronous, semi-synchronous and asynchronous modes (Theorem 3).

The number of robots matters: for $k = 1$ the robot's only view is $(n)$, so it either never moves or reaches every position, and $\mathrm{SAFETY}$ reduces to a Presburger sentence, which is decidable.

When at most one robot can move in any configuration, the three semantics have the same reachable configurations; the same paper shows that safety is decidable in the synchronous and semi-synchronous modes, by reduction to satisfiability of existential Presburger formulas.

## Depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Machine-like ring words for the two-counter simulation](machine-like-ring-word.md)
- [Decoding a stable ring word into a two-counter configuration](decode-stable-two-counter-ring.md)
- [Stale views prescribe no move in uniquely sequentializable ring protocols](stale-ring-views-cannot-move.md)
- [Repeated reachability for zero-initializing three-counter machines](three-counter-repeated-reachability.md)

## Expansion

For Theorem 2, the machine-like word and stable decoding specify where the 42-robot construction stores the two counter values and the instruction index. The stale-view invariant controls pending moves in the uniquely sequentializable simulation. The remaining steps of the reduction from deterministic two-counter halting are the Presburger protocol construction, preservation of the machine-like shape under the simulation rules, and correctness in both directions between machine steps and successive stable encodings. The collision argument must show that delaying a move authorized at the initial encoding until the halting encoding is reached can cause a collision, and conversely that any collision from a collision-free start witnesses a simulation from the initial encoding to a halting encoding. The existence direction also requires showing that one sufficiently large ring accommodates the full finite halting computation.

For Theorem 3, the source problem is repeated reachability for deterministic three-counter zero-initializing bounded-strongly-cyclic machines. Its undecidability is still a separate prerequisite; the ring-robot paper cites Mayr for that result. The reduction also requires the three-counter gap encoding, correctness and progress between stable encodings, and the treatment of insufficient space by collision on overflow. The remaining argument must relate infinite space-bounded machine runs to the existence of a ring size and starting configuration from which no goal is reachable, and justify the equivalence under the synchronous, semi-synchronous, and asynchronous schedulers.

## Sources

- Arnaud Sangnier, Nathalie Sznajder, Maria Potop-Butucaru and Sébastien Tixeuil, "Parameterized verification of algorithms for oblivious robots on a ring", Formal Methods in Computer-Aided Design (FMCAD 2017), pp. 212–219, 2017, <https://doi.org/10.23919/FMCAD.2017.8102262>; journal version Formal Methods in System Design 56, pp. 55–89, 2019, <https://doi.org/10.1007/s10703-019-00335-y>; Section 2 (the formal model, protocols and the three semantics, the two problems), Theorem 2 and Theorem 3 (main statement) of Section 3 with their proofs in Appendices B and C, Theorem 1 (uniquely-sequentializable protocols) of Section 2, and Theorem 4 (decidability of safety in the synchronous and semi-synchronous modes) of arXiv:1706.05193v1, read at <https://arxiv.org/abs/1706.05193v1>.
