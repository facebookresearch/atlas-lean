# Good segments are the maxima of active sets

This page concerns the plane-sweep filter for weighted alignment segments laid out on a query. It asks which ranges of the sweep must be inspected to find every segment that is not dominated at all of its positions by higher-scoring segments.

**Problem.** Let the candidate mappings of a query be $n$ weighted intervals $s = ([b_s, e_s], w_s)$ with integer endpoints $b_s \le e_s$ on the query coordinate, weighted by alignment score; segment $s$ covers the integer positions $x$ with $b_s \le x \le e_s$. A segment is *redundant* iff at every position $x \in [b_s, e_s]$ it is covered by some segment of strictly higher score; it is *good* otherwise. Scores need not be distinct. The task is to output all good segments.

**Order.** Compare segments by score, breaking ties by start position: $s \prec s'$ iff $w_s < w_{s'}$, or $w_s = w_{s'}$ and $b_s < b_{s'}$.

**Events.** Treat segment $s$ as the half-open interval $[b_s, e_s + 1)$: it has a start event at $b_s$ and an end event at $e_s + 1$. Let $x_1 < x_2 < \dots < x_k$ ($k \le 2n$) be the distinct event coordinates. On each range $[x_j, x_{j+1})$ the set of segments covering a position does not change; call it the active set $A_j$.

**Algorithm.** Sweep the event coordinates in increasing order, maintaining in a height-balanced binary search tree $\mathcal L$ (keyed by $\prec$) the active segments. At each coordinate $x_j$, first process all events at $x_j$ together (delete every segment ending there and insert every segment starting there), so that $\mathcal L$ holds $A_j$. Then, if $\mathcal L$ is nonempty and $j < k$, mark as good the segments of maximum score in $\mathcal L$ by walking from the maximum through its predecessors while the score stays maximal, stopping early as soon as an already-marked segment is reached.

**Lemma.** A segment $s$ is good iff for some $j$ with $[x_j, x_{j+1}) \cap [b_s, e_s + 1) \ne \varnothing$ it has the maximum score in $A_j$; so evaluating $\mathcal L$ once per nonempty constant-active range, after all events at its left end are processed, suffices.

## Expansion

A position $x$ with $b_s \le x \le e_s$ lies in exactly one range $[x_j, x_{j+1})$, and that range lies inside $[b_s, e_s + 1)$ because $b_s$ and $e_s + 1$ are event coordinates; the segments covering $x$ are exactly $A_j$. So $s$ fails to be dominated at $x$ iff it has the maximum score in $A_j$, and the ranges meeting $[b_s, e_s + 1)$ are those contained in it. Coincident events must be processed together: if a segment ending at $e$ and one starting at $e + 1$ were handled one at a time, the tree would briefly hold a set that covers no position. Testing only at input endpoints is not enough: with integer segments $[1, 9]$ of score $1$ and $[0, 3]$, $[7, 10]$ of score $2$, the first segment is the only one covering positions $4, \dots, 6$, so it is good, yet at every one of the endpoints $0, 1, 3, 7, 9, 10$ it is covered by a segment of score $2$ or absent.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics (2018), Section 2.2.3, Lemma 1, <https://doi.org/10.1093/bioinformatics/bty597> (PMC6129286).
