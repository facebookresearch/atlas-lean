# Put functions of very well-behaved lenses

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Fischer, Hu and Pacheco characterize the put functions of very well-behaved
lenses by adding PutPut to either of the two equivalent criteria below (not read; unverified).

Specifically, there is a total $g : S \to V$ with $p(s,g(s))=s$ for each
$s \in S$, $g(p(s,v))=v$ for all $s \in S$ and $v \in V$, and

$$p(p(s,v),w)=p(s,w) \quad (s\in S,\ v,w\in V)$$

if and only if $p$ satisfies the displayed PutPut law and either of the
following equivalent conditions:

1. Each source is fixed by some view (SourceStability), and equal output
   sources imply equal input views (ViewDetermination).
2. Every source is the output of some update (PutSurjectivity), the map
   $v \mapsto p(s,v)$ is injective for each $s \in S$ (PutInjectivity), and
   $p(p(s,v),v)=p(s,v)$ for all $s \in S$ and $v \in V$ (PutTwice).

No nonemptiness assumption is made on $S$ or $V$.

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Source stability of a lens put](lens-put-source-stability.md)
- [View determination for a lens put](lens-put-view-determination.md)
- [Surjectivity of a lens put](lens-put-surjectivity.md)
- [Injectivity of a lens put in the view](lens-put-injectivity.md)
- [PutTwice law for lenses](lens-put-twice.md)

## Proof depends on

- [Source stability and view determination characterize lens puts](source-stability-and-view-determination-characterize-lens-put.md)
- [Equivalent criteria for a well-behaved lens put](equivalent-criteria-for-well-behaved-lens-put.md)

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 5, Theorem 2 with proof and the remark adding PutPut)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
