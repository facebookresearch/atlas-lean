# A well-behaved lens satisfies PutTwice

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Let $g : S \to V$ be a total get function.
Suppose $(g,p)$ is well behaved: $p(s,g(s))=s$ for each $s \in S$ (GetPut),
and $g(p(s,v))=v$ for each $s \in S$ and $v \in V$ (PutGet).
Fischer, Hu and Pacheco state that $p$ then satisfies PutTwice, that is,
$p(p(s,v),v)=p(s,v)$ for all $s \in S$ and $v \in V$ (not read; unverified).

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [PutTwice law for lenses](lens-put-twice.md)

## Proof depends on

None.

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 3 and Proposition 1)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
