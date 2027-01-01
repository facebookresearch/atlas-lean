# GetPut implies source stability

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Let $g : S \to V$ be a total get function.
Fischer, Hu and Pacheco state that if GetPut holds, meaning $p(s,g(s))=s$ for
every $s \in S$, then $p$ is source-stable: for every $s \in S$ some
$v \in V$ satisfies $p(s,v)=s$ (not read; unverified). PutGet is not required.

## Depends on

- [Source stability of a lens put](lens-put-source-stability.md)

## Proof depends on

None.

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 3 and Proposition 1)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
