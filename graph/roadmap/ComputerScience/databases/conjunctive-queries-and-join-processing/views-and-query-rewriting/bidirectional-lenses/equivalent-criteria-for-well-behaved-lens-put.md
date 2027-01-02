# Equivalent criteria for a well-behaved lens put

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Fischer, Hu and Pacheco state that the following two conditions on $p$
are equivalent (not read; unverified):

1. Each source is fixed by some view (SourceStability), and any two updates
   with the same output source used the same view (ViewDetermination).
2. Every source is the output of some update (PutSurjectivity), the update
   map $v \mapsto p(s,v)$ is injective at each $s \in S$ (PutInjectivity),
   and $p(p(s,v),v)=p(s,v)$ for every $s \in S$ and $v \in V$ (PutTwice).

Neither set is required to be nonempty.

## Depends on

- [Source stability of a lens put](lens-put-source-stability.md)
- [View determination for a lens put](lens-put-view-determination.md)
- [Surjectivity of a lens put](lens-put-surjectivity.md)
- [Injectivity of a lens put in the view](lens-put-injectivity.md)
- [PutTwice law for lenses](lens-put-twice.md)

## Proof depends on

- [Source stability and view determination characterize lens puts](source-stability-and-view-determination-characterize-lens-put.md)
- [A well-behaved lens satisfies PutTwice](well-behaved-lens-satisfies-put-twice.md)
- [Put surjectivity and PutTwice imply source stability](lens-put-surjectivity-and-put-twice-imply-source-stability.md)
- [Put injectivity and PutTwice imply view determination](lens-put-injectivity-and-put-twice-imply-view-determination.md)

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 5, Theorem 2 with proof)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
