# Is variable-dimension WL equivalence on connected subcubic graphs EXPTIME-complete?

Given binary $k\ge2$ and a pair of uncolored simple graphs encoded by their separately framed binary orders and row-major adjacency matrices, accept exactly when both have the same positive order, both are connected of maximum degree at most three, and their joint $k$-WL tuple histograms agree in all rounds. Joint refinement starts from all tuple equality and adjacency facts and at each update pairs the old color with the multiset of vectors of old colors for replacing each coordinate by the same vertex. This is the statement that this restricted language is complete for EXPTIME under polynomial-time many-one reductions on binary words. Deciders and reductions use the same [finite multitape machine and full-tape output convention](../../../structural-complexity/time-and-space-classes/time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md), with a separate budget of $2^{c(L+1)^d}$ for each decider and $c(L+1)^d$ for each reduction. Malformed words are not members.

On graphs without the connectivity and degree restrictions, Berkholz writes that "Regarding the classical complexity, $L^k$-equivalence as well as $C^k$-equivalence is complete for polynomial time [9], but it is an open problem whether the problems are complete for EXPTIME when $k$ is part of the input" (Section 4). Seppelt proves as his Theorem 5 that "The problem of deciding given graphs $G$ and $H$ and an integer $k \in \mathbb{N}$ whether $G$ and $H$ are $k$-WL indistinguishable is coNP-hard under polynomial-time many-one reductions", and writes that "Theorem 5 is a first step towards resolving a question posed by Berkholz [7]: Is the decision problem in Theorem 5 EXPTIME-complete?" (Section 1, p. 82:3). Lichter, Raßmann and Schweitzer prove as their Theorem 19 that "The problem of deciding, for a given pair of graphs $G$ and $H$ and a natural number $k\geq 1$, whether $G\equiv_{k\text{-}\mathrm{WL}}H$ is co-NP-hard, both over uncolored simple graphs, and over simple graphs with $4$-bounded abelian color classes" (Section 5). A 2026 preprint claims a proof of the statement: OpenAI, "Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs", writes "Deciding joint-update k-dimensional Weisfeiler–Leman equivalence is EXPTIME-complete when the two graphs are given by explicit adjacency matrices and $k \ge 2$ is encoded in binary. The result holds even for connected simple uncolored graphs of equal positive order and maximum degree at most three" (abstract) and states as its Theorem 1.1 "Both WL-Equiv and Subcubic-WL-Equiv are EXPTIME-complete under deterministic polynomial-time many-one reductions" (Section 1).

## Depends on

- [Finite multitape computation and full-tape binary output](../../../structural-complexity/time-and-space-classes/time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md)
- For each graph, the order is encoded by as many $1$ bits as the numeral has bits, a $0$ delimiter, and the binary digits of its order, least significant first; the full row-major binary matrix follows. The two encodings are concatenated, then the dimension is written using the same framing as the orders.
- Connected positive-order subcubic inputs and exact graph-code validity.

## Proof outline

A plan for a statement that no refereed source proves.

Demonstrate that reductions produce the restricted class without changing acceptance, and that membership is decided on all encoded words. The unrestricted language alone cannot establish hardness under this promise.

- Hardness transformation with connectivity, subcubic degree and same-order guarantees, and the inherited exponential upper bound after checking those restrictions.

## Sources

- C. Berkholz, "Lower bounds for existential pebble games and k-consistency tests", *Logical Methods in Computer Science* 9(4:2) (2013), 1–23, Section 4, <https://doi.org/10.2168/LMCS-9(4:2)2013>. The full version of the paper in the 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012), 25–34, <https://doi.org/10.1109/LICS.2012.14>.
- T. Seppelt, "An Algorithmic Meta Theorem for Homomorphism Indistinguishability", 49th International Symposium on Mathematical Foundations of Computer Science (MFCS 2024), LIPIcs 306 (2024), 82:1–82:19, Section 1 (Theorem 5), p. 82:3, <https://doi.org/10.4230/LIPIcs.MFCS.2024.82>.
- M. Lichter, S. Raßmann and P. Schweitzer, "Computational Complexity of the Weisfeiler-Leman Dimension", 33rd EACSL Annual Conference on Computer Science Logic (CSL 2025), LIPIcs 326 (2025), 13:1–13:22, Section 5 (Theorem 19), p. 13:13, <https://doi.org/10.4230/LIPIcs.CSL.2025.13>.
- OpenAI, "Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs", preprint, September 25, 2026, abstract and Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026/paper.pdf>.
