# Properties of a put function

Five properties of the update function of a lens, each stated without reference to a get function.

Let $S$ be a set of sources and $V$ a set of views, and let $\mathit{put} : S \to V \to S$ be a total function, written $\mathit{put}\,s\,v$. Then $\mathit{put}$ satisfies

- **SourceStability** if for every $s \in S$ there is $v \in V$ with $\mathit{put}\,s\,v = s$;
- **ViewDetermination** if $\mathit{put}\,s\,v = \mathit{put}\,s'\,v'$ implies $v = v'$, for all $s, s' \in S$ and $v, v' \in V$;
- **PutSurjectivity** if for every $s \in S$ there are $s' \in S$ and $v \in V$ with $\mathit{put}\,s'\,v = s$, that is, the map $(s', v) \mapsto \mathit{put}\,s'\,v$ from $S \times V$ to $S$ is surjective;
- **PutInjectivity** if for every $s \in S$ the map $v \mapsto \mathit{put}\,s\,v$ from $V$ to $S$ is injective;
- **PutTwice** if $\mathit{put}\,(\mathit{put}\,s\,v)\,v = \mathit{put}\,s\,v$ for all $s \in S$ and $v \in V$.

## Remarks

The source's claims beyond the statement above. "SourceStability requires that every source is stable under a certain update. It implies that put is surjective in the following sense (equivalent to surjectivity of uncurry put.)" (Section 3). "ViewDetermination requires that a view used to update a source can be determined from the result of an update, regardless of the original source. It implies the following injectivity property of put functions." (Section 3). "PutTwice is weaker than PutPut, because it only requires source updates to be independent of previous updates that were using the same view." (Section 3; PutPut is the law of [very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)).

## Depends on

None.

## Proof depends on

This is a definition.

## Sources

- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223](https://doi.org/10.1007/978-3-319-19797-5_10): Section 2 (surjectivity and injectivity) and Section 3 (SourceStability, PutSurjectivity, ViewDetermination, PutInjectivity and PutTwice)
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223, authors' copy — readable copy](https://zhenjiang888.github.io/pub/mpc15.pdf)
