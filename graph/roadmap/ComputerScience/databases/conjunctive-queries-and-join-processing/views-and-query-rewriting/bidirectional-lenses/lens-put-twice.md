# PutTwice law for lenses

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Fischer, Hu and Pacheco's **PutTwice** condition says that repeating the same
view update leaves the result of the first update unchanged:
$p(p(s,v),v)=p(s,v)$ for every $s \in S$ and $v \in V$ (not read; unverified).

## Depends on

None.

## Proof depends on

None.

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 3 (PutTwice))][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
