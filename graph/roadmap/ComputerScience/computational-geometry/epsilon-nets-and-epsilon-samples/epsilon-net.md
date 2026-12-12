# ε-net of a range space

A *range space* is a pair $(X, R)$ of a set $X$, the *ground set*, and a family $R$ of subsets of $X$, the *ranges*; $X$ and $R$ may be infinite.

For a finite set $x$ and a real number $\varepsilon$, a finite multiset $N$ is an *$\varepsilon$-net* for $x$ if $x$ is nonempty and contained in $X$, $0 \le \varepsilon \le 1$, every point of $N$ lies in $x$, and every range $r \in R$ with $m(r) \ge \varepsilon$ contains a point of $N$, where $m(r) = |r \cap x| / |x|$ is the *measure* of $r$. An ordinary subset of $x$ is the multiset without repetitions, and repetitions do not affect whether a range contains a point of $N$.

## Remarks

The source's claims beyond the statement above.

- For $Y \subseteq X$ let $R|_Y = \{r \cap Y : r \in R\}$, the ranges restricted to $Y$. A finite set $Y$ is *shattered* if $R|_Y$ contains every subset of $Y$, and the *VC dimension* of $(X, R)$ is the supremum of the sizes of the finite shattered subsets of $X$, which is $\infty$ if there are arbitrarily large ones (Har-Peled, Section 7.1).
- Let $x \subseteq X$ be finite and nonempty and $0 \le \varepsilon \le 1$. A nonempty finite multiset $C$ of points of $x$ is an *$\varepsilon$-sample* for $x$ if $|m(r) - |C \cap r| / |C|| \le \varepsilon$ for every range $r \in R$, counting $C \cap r$ and $C$ with multiplicity (Har-Peled, Section 7.3).

## Related topics

- [Epsilon-net of a sample for a class of events](../../machine-learning/pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-of-a-sample.md): the corresponding notion for a class of events under a probability measure.

## Sources

- S. Har-Peled, *Geometric Approximation Algorithms*, revised online chapter "On complexity, sampling, ε-nets and ε-samples" (Chapter 7), <https://sarielhp.org/book/chapters/vc_dim.pdf>: Definitions 7.1.1, 7.1.2 and 7.1.4 (range spaces, measure, shattering and VC dimension), Definition 7.3.1 (ε-sample) and Definition 7.3.3 (ε-net)
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 36, "Range Spaces" and the definition of VC-dimension
