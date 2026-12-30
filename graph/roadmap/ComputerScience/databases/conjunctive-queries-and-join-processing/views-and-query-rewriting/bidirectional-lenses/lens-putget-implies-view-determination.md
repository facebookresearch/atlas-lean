# PutGet implies view determination

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Let $g : S \to V$ be a total get function.
Fischer, Hu and Pacheco state that if PutGet holds, meaning $g(p(s,v))=v$
for every $s \in S$ and $v \in V$, then $p$ is view-determining: if
$p(s,v)=p(t,w)$ for $s,t \in S$ and $v,w \in V$, then $v=w$ (not read; unverified).
GetPut is not required.

## Depends on

- [View determination for a lens put](lens-put-view-determination.md)

## Proof depends on

None.

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 3 and Proposition 1)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
