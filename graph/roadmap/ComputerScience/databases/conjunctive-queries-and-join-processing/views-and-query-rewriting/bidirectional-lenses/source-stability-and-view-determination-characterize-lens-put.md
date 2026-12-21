# Source stability and view determination characterize lens puts

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Fischer, Hu and Pacheco characterize when $p$ admits a well-behaved get:
there is at most one total $g : S \to V$ satisfying GetPut and PutGet (not read; unverified),

$$p(s,g(s))=s \quad (s\in S), \qquad g(p(s,v))=v \quad (s\in S,\ v\in V).$$

There is such a $g$ exactly when every $s \in S$ is fixed by some $v \in V$
(SourceStability) and $p(s,v)=p(t,w)$ implies $v=w$ for all $s,t \in S$ and
$v,w \in V$ (ViewDetermination). In that case, for each $s \in S$, $g(s)$
is the unique $v \in V$ with $p(s,v)=s$.

If $S$ is empty, the unique get is the empty function. If $S$ is nonempty
and $V$ is empty, SourceStability fails and there is no get.

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Source stability of a lens put](lens-put-source-stability.md)
- [View determination for a lens put](lens-put-view-determination.md)

## Proof depends on

- [GetPut implies source stability](lens-getput-implies-source-stability.md)
- [PutGet implies view determination](lens-putget-implies-view-determination.md)

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 3 and Proposition 1; Section 4, Theorem 1 with proof)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
