# A source-stable, view-determining put function has exactly one well-behaved get

A put function satisfying SourceStability and ViewDetermination belongs to exactly one well-behaved lens.

Let $S$ and $V$ be sets and let $\mathit{put} : S \to V \to S$ be a total function satisfying SourceStability and ViewDetermination ([properties of a put function](properties-of-put-functions.md)). Then there is exactly one function $\mathit{get} : S \to V$ such that $\mathit{get}$ and $\mathit{put}$ form a [well-behaved lens](well-behaved-and-very-well-behaved-lenses.md), that is, satisfy GetPut, $\mathit{put}\,s\,(\mathit{get}\,s) = s$ for all $s \in S$, and PutGet, $\mathit{get}\,(\mathit{put}\,s\,v) = v$ for all $s \in S$ and $v \in V$. This function sends each $s \in S$ to the unique $v \in V$ with $\mathit{put}\,s\,v = s$.

## Proof sketch

Uniqueness: if $\mathit{get}_1$ and $\mathit{get}_2$ both form well-behaved lenses with $\mathit{put}$, then for every $s$, by GetPut for $\mathit{get}_2$ and PutGet for $\mathit{get}_1$,

$$
\mathit{get}_1\,s = \mathit{get}_1\bigl(\mathit{put}\,s\,(\mathit{get}_2\,s)\bigr) = \mathit{get}_2\,s.
$$

Existence: by SourceStability each $s$ has some $v$ with $\mathit{put}\,s\,v = s$, and by ViewDetermination this $v$ is unique; set $\mathit{get}\,s = v$. GetPut then holds by the definition of $\mathit{get}$. For PutGet, $\mathit{get}\,(\mathit{put}\,s\,v)$ is the view $v'$ with $\mathit{put}\,(\mathit{put}\,s\,v)\,v' = \mathit{put}\,s\,v$, and ViewDetermination gives $v' = v$.

## Remarks

The source's claims beyond the statement above. "The following theorem shows that the put function in a well-behaved lens determines the corresponding get function and that every put function which satisfies the properties identified in Section 3 is part of a well-behaved lens." (Section 4). "Consequently, getFirst and putFirst form a well-behaved lens between an arbitrary type of pairs and the type of their first components. Specialized to the type $(\mathbb{R}^+, \mathbb{R}^+) \to \mathbb{R}^+$, the function getFirst also forms a well-behaved lens with a different put function" (Section 1, Example 1, with $\mathit{getFirst}\,(x, y) = x$, $\mathit{putFirst}\,(x, y)\,v = (v, y)$ and the different put function $\mathit{putScaled}\,(x, y)\,v = (v, v \cdot y / x)$). "Example 1 shows an inherent ambiguity in the definition of (very) well-behaved lenses based on get alone: the same get function can be combined with different put functions to form a valid lens." (Section 1).

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Properties of a put function](properties-of-put-functions.md)

## Proof depends on

None.

## Sources

- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223](https://doi.org/10.1007/978-3-319-19797-5_10): Section 4, Theorem 1 with its proof; Section 1, Example 1 (two put functions for one get function)
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223, authors' copy — readable copy](https://zhenjiang888.github.io/pub/mpc15.pdf)
