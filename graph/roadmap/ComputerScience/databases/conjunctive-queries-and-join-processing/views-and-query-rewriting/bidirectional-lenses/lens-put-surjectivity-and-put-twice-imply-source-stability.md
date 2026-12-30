# Put surjectivity and PutTwice imply source stability

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Suppose every $t \in S$ occurs as $p(s,v)$ for some $s \in S$ and $v \in V$
(PutSurjectivity), and $p(p(s,v),v)=p(s,v)$ for all $s \in S$ and $v \in V$
(PutTwice). Fischer, Hu and Pacheco state that $p$ is then source-stable:
for each $t \in S$ there is a $v \in V$ with $p(t,v)=t$ (not read; unverified).

## Depends on

- [Source stability of a lens put](lens-put-source-stability.md)
- [Surjectivity of a lens put](lens-put-surjectivity.md)
- [PutTwice law for lenses](lens-put-twice.md)

## Proof depends on

None.

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 5, Theorem 2 with proof)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
