# Constant-ratio approximation for unweighted nearest neighbor interchange distance

DasGupta, He, Jiang, Li, Tromp, Wang and Zhang ask whether there exists a polynomial-time constant-ratio approximation algorithm for the nearest neighbor interchange distance between unweighted evolutionary trees, or whether the known $O(\log n)$ ratio is the best possible.

**Distance.** Let $X$ be a set of $n\ge 4$ labels and consider unrooted binary trees with leaf set $X$ and no edge weights. A nearest neighbor interchange (nni) operation picks an internal edge, whose removal leaves four subtrees $A,B,C,D$ grouped as $AB\,|\,CD$, and swaps two subtrees across it to give $AC\,|\,BD$ or $AD\,|\,BC$. The nni distance $d_{\mathrm{nni}}(T_1,T_2)$ is the least number of nni operations transforming $T_1$ into $T_2$. An algorithm has approximation ratio $\rho$ if it always outputs a sequence of at most $\rho\cdot d_{\mathrm{nni}}(T_1,T_2)$ nni operations from $T_1$ to $T_2$.

**Question.** Give a polynomial-time approximation algorithm with constant ratio for the nni distance on unweighted evolutionary trees, or prove that the ratio $O(\log n)$ is the best possible.

## What would settle it

A polynomial-time algorithm with ratio bounded by a constant independent of $n$; or a proof that, under a standard complexity assumption, no polynomial-time algorithm achieves ratio $o(\log n)$.

## Status

Status (as of 2026-12-12): Open problem as posed by DasGupta, He, Jiang, Li, Tromp, Wang and Zhang (1998, Section 7 "Open Questions", Question 1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source states: "Give a constant ratio approximation algorithm for the nni distance on unweighted evolutionary trees or prove that the ratio $O(\log n)$ is the best possible." The same chapter states that computing the nni distance between two labeled or unlabeled trees is NP-complete (its Theorem 1) and that the nni distance can be approximated in polynomial time within a factor $\log n+O(1)$ (its Theorem 5); DasGupta, He, Jiang, Li, Tromp and Zhang give these results in their DIMACS paper. Each nni operation changes exactly one split, as recorded on [the page on Robinson–Foulds distances of rearrangement moves](partition-trees-under-topological-rearrangements/robinson-foulds-distances-of-nni-spr-and-tbr-moves.md).

## Depends on

- [Robinson–Foulds distances of NNI, SPR and TBR moves](partition-trees-under-topological-rearrangements/robinson-foulds-distances-of-nni-spr-and-tbr-moves.md)

## Proof depends on

None.

## Expansion

A formal statement defines unrooted binary leaf-labeled trees without edge weights, the nni operation, the nni distance, and approximation algorithms with a given ratio. The question is a disjunction posed by the source: either there exist a constant $c$ and a polynomial-time algorithm with ratio $c$, or no polynomial-time algorithm has ratio $o(\log n)$ under a stated complexity hypothesis.

## Sources

- B. DasGupta, X. He, T. Jiang, M. Li, J. Tromp, L. Wang, L. Zhang, "Computing distances between evolutionary trees", in D.-Z. Du and P. M. Pardalos (eds.), *Handbook of Combinatorial Optimization*, Kluwer Academic Publishers (1998), 35–76 (Springer pagination 781–822), Section 7. <https://doi.org/10.1007/978-1-4613-0303-9_11>; open-access copy at <https://ir.cwi.nl/pub/1920>
- B. DasGupta, X. He, T. Jiang, M. Li, J. Tromp, L. Zhang, "On computing the nearest neighbor interchange distance", in *Discrete Mathematical Problems with Medical Applications*, DIMACS Series in Discrete Mathematics and Theoretical Computer Science 55 (2000), 125–143. <https://doi.org/10.1090/dimacs/055/09>
