# Is unrestricted variable-dimension WL equivalence EXPTIME-complete?

An input is two consecutive graph encodings (order as a unary length prefix of the binary numeral followed by its bits, then the full row-major adjacency matrix) followed by a similarly framed binary $k\ge2$. Graphs are finite, simple and uncolored. Membership requires equality of their tuple-color histograms at every round of joint $k$-dimensional refinement: initialize by all tuple equalities and adjacencies and at each round retain the old color and the multiset over vertices $z$ of the full vectors of old colors obtained by replacing each coordinate in turn with $z$. Malformed inputs are not members. This is the statement that this language is EXPTIME-complete. In the finite multitape machine model a fixed finite-state, finite-alphabet multitape binary machine halts with a single bit in time $2^{c(L+1)^d}$ on all input words; hardness is under total polynomial-time many-one reductions in that machine model (replacing the first tape by the result word).

Berkholz writes that "Regarding the classical complexity, $L^k$-equivalence as well as $C^k$-equivalence is complete for polynomial time [9], but it is an open problem whether the problems are complete for EXPTIME when $k$ is part of the input" (Section 4). Seppelt proves as his Theorem 5 that "The problem of deciding given graphs $G$ and $H$ and an integer $k \in \mathbb{N}$ whether $G$ and $H$ are $k$-WL indistinguishable is coNP-hard under polynomial-time many-one reductions", and writes that "Theorem 5 is a first step towards resolving a question posed by Berkholz [7]: Is the decision problem in Theorem 5 EXPTIME-complete?" (Section 1, p. 82:3). Lichter, Raßmann and Schweitzer prove as their Theorem 19 that "The problem of deciding, for a given pair of graphs $G$ and $H$ and a natural number $k\geq 1$, whether $G\equiv_{k\text{-}\mathrm{WL}}H$ is co-NP-hard, both over uncolored simple graphs, and over simple graphs with $4$-bounded abelian color classes" (Section 5). A 2026 preprint claims a proof of the statement: OpenAI, "Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs", writes "Deciding joint-update k-dimensional Weisfeiler–Leman equivalence is EXPTIME-complete when the two graphs are given by explicit adjacency matrices and $k \ge 2$ is encoded in binary" (abstract) and states as its Theorem 1.1 "Both WL-Equiv and Subcubic-WL-Equiv are EXPTIME-complete under deterministic polynomial-time many-one reductions" (Section 1).

## Depends on

- [Finite multitape computation and full-tape binary output](../../../structural-complexity/time-and-space-classes/time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md)
- Joint tuple histogram equivalence, full binary encodings and their validity checks, and finite-alphabet local multitape EXPTIME and reduction semantics.

## Proof outline

A plan for a statement that no refereed source proves.

Separate the upper bound from the hardness transformation. Prove the model bridge with the exact halt/output relation; do not identify dimension encoded in binary with any fixed-dimension bound. The connected subcubic restriction is a separate statement.

- Exponential-time decision procedure and unconditional hardness reduction for the unrestricted language.

## Sources

- C. Berkholz, "Lower bounds for existential pebble games and k-consistency tests", *Logical Methods in Computer Science* 9(4:2) (2013), 1–23, Section 4, <https://doi.org/10.2168/LMCS-9(4:2)2013>. The full version of the paper in the 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012), 25–34, <https://doi.org/10.1109/LICS.2012.14>.
- T. Seppelt, "An Algorithmic Meta Theorem for Homomorphism Indistinguishability", 49th International Symposium on Mathematical Foundations of Computer Science (MFCS 2024), LIPIcs 306 (2024), 82:1–82:19, Section 1 (Theorem 5), p. 82:3, <https://doi.org/10.4230/LIPIcs.MFCS.2024.82>.
- M. Lichter, S. Raßmann and P. Schweitzer, "Computational Complexity of the Weisfeiler-Leman Dimension", 33rd EACSL Annual Conference on Computer Science Logic (CSL 2025), LIPIcs 326 (2025), 13:1–13:22, Section 5 (Theorem 19), p. 13:13, <https://doi.org/10.4230/LIPIcs.CSL.2025.13>.
- OpenAI, "Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs", preprint, September 25, 2026, abstract and Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026/paper.pdf>.
