# Corresponder graph satisfiability is undecidable

**Theorem.** There is no algorithm that, given a finite pointer graph $G$, decides whether there exists a corresponder graph $H$ with $H\to G$. Here $H\to G$ means that $H$ satisfies the regular graph constraint given by $G$.

## Proof sketch

Given a Post correspondence instance consisting of pairs of nonempty words, the reduction constructs a finite graph $G$. It has a pair of choice vertices for each tile, and two copies of each letter position in the upper and lower words, with additional variants for marking word starts. In any homomorphism from a corresponder graph, the $C$-chain follows the choice vertices in pairs, selecting a nonempty sequence of tiles. The $U$- and $L$-chains follow the letter positions. The label-$2$ edges between the chains enforce equality of the letters at each common position.

The word-start markers force the chain segments to match the selected tiles, rather than merely spelling two strings with the same letters. On the upper chain, applying the label-$2$ successor twice from $U_{2j}$ reaches the root exactly at an upper start position $j$; on the lower chain the corresponding test starts from $L_{2j+1}$. The constraint graph allows those two-edge paths to the root exactly at the corresponding word starts. The label-$1$ edges follow each word in order and allow a jump to another start or to null only at the end of a word. This gives a Post correspondence solution from any such homomorphism. Conversely, a solution gives the two start sequences by taking the lengths of the preceding upper and lower words, and gives a homomorphism by mapping the chains to the selected tiles and their letter positions. If a solution uses only one tile occurrence, repeating it twice ensures at least two occurrences and at least two letters in the common word, as required by the definition of a corresponder graph.

## Depends on

- [Graph](pointer-graph.md)
- [Corresponder graphs](corresponder-graphs.md)
- [Satisfiability over a class](satisfiable-over.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Homomorphism](is-hom.md) — preservation of edge labels and of the root and null tests.

## Remarks

The cited version is an unrefereed technical report.

## Sources

- Viktor Kuncak and Martin Rinard, *Typestate Checking and Regular Graph Constraints*, MIT-LCS-TR-863, 2002, [arXiv version 1](https://arxiv.org/pdf/cs/0408014v1). Section 3.2, Definition 33, Theorem 34, Proposition 35 and Claim 36, pp. 8–11; Figure 4, p. 9.
