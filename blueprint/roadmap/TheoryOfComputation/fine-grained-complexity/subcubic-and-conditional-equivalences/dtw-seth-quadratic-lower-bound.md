# SETH quadratic lower bound for Dynamic Time Warping

Computing the Dynamic Time Warping (DTW) distance between two one-dimensional curves of length $n$ over a five-symbol alphabet admits no $O(n^{2 - \varepsilon})$-time algorithm for any $\varepsilon > 0$ unless the Orthogonal Vectors Hypothesis and SETH fail.

## Statement

Assume the Orthogonal Vectors Hypothesis (hence under SETH). Then for every constant $\varepsilon > 0$, there is no algorithm computing the Dynamic Time Warping (DTW) distance between two one-dimensional curves (sequences of length $n$ over a constant-size alphabet of five values) in time $O(n^{2 - \varepsilon})$.

## Proof

Following Bringmann–Künnemann's alignment-gadget framework from Orthogonal Vectors on $N$ vectors in $\{0,1\}^d$ ($d = O(\log N)$), encode each vector $a_i \in A$ and $b_j \in B$ as a constant-alphabet sequence gadget whose pairwise DTW cost takes a strictly lower value when $\langle a_i, b_j \rangle = 0$ than when $\langle a_i, b_j \rangle \ge 1$. Combining all $N$ gadgets with separator padding yields two sequences of length $n = O(N \cdot \mathrm{poly}(d)) = N^{1 + o(1)}$ whose global DTW traversal cost falls below a fixed threshold if and only if some pair $(a_i, b_j)$ is orthogonal, giving an $(N^2, n^2)$-reduction from OV to DTW.

## Depends on

- [SETH implies the Orthogonal Vectors hypothesis](../fine-grained-hypotheses/seth-implies-the-orthogonal-vectors-hypothesis.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Proof depends on

- [SETH implies the Orthogonal Vectors hypothesis](../fine-grained-hypotheses/seth-implies-the-orthogonal-vectors-hypothesis.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Background

- [No strongly subquadratic Fréchet algorithm under the strong exponential time hypothesis](../../../ComputerScience/computational-geometry/curve-similarity/no-strongly-subquadratic-frechet-algorithm-under-the-strong-exponential.md): Analogous SETH quadratic lower bound for discrete and continuous Fréchet distance.
- [SETH quadratic lower bound for Longest Common Subsequence](lcs-seth-quadratic-lower-bound.md): SETH quadratic lower bound for Longest Common Subsequence.

## Sources

- K. Bringmann and M. Künnemann, "Quadratic conditional lower bounds for string problems and dynamic time warping", *Proceedings of the 56th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 79–97, 2015, [https://doi.org/10.1109/FOCS.2015.15](https://doi.org/10.1109/FOCS.2015.15).
