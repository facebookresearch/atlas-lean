# Put injectivity and PutTwice imply view determination

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Suppose $v \mapsto p(s,v)$ is injective for each $s \in S$ (PutInjectivity),
and $p(p(s,v),v)=p(s,v)$ for all $s \in S$ and $v \in V$ (PutTwice).
Fischer, Hu and Pacheco state that $p$ is then view-determining: for all
$s,t \in S$ and $v,w \in V$, $p(s,v)=p(t,w)$ implies $v=w$ (not read; unverified).

## Depends on

- [View determination for a lens put](lens-put-view-determination.md)
- [Injectivity of a lens put in the view](lens-put-injectivity.md)
- [PutTwice law for lenses](lens-put-twice.md)

## Proof depends on

None.

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 5, Theorem 2 with proof)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
