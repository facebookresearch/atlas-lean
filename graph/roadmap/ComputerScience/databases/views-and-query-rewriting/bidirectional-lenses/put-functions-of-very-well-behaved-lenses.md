# Put functions of very well-behaved lenses

The put functions of very well-behaved lenses are characterized by adding the PutPut law to either characterization of the put functions of well-behaved lenses.

Let $S$ and $V$ be sets and let $\mathit{put} : S \to V \to S$ be a total function. The following are equivalent:

1. there is a function $\mathit{get} : S \to V$ such that $\mathit{get}$ and $\mathit{put}$ form a [very well-behaved lens](well-behaved-and-very-well-behaved-lenses.md): GetPut, $\mathit{put}\,s\,(\mathit{get}\,s) = s$, and PutGet, $\mathit{get}\,(\mathit{put}\,s\,v) = v$, hold for all $s \in S$ and $v \in V$, and PutPut, $\mathit{put}\,(\mathit{put}\,s\,v')\,v = \mathit{put}\,s\,v$, holds for all $s \in S$ and $v, v' \in V$;
2. $\mathit{put}$ satisfies SourceStability, ViewDetermination and PutPut;
3. $\mathit{put}$ satisfies PutSurjectivity, PutInjectivity, PutTwice and PutPut.

SourceStability, ViewDetermination, PutSurjectivity, PutInjectivity and PutTwice are the [properties of a put function](properties-of-put-functions.md).

## Proof sketch

PutPut mentions only $\mathit{put}$. A very well-behaved lens is well behaved, so (1) implies (2) by [the properties of the put function of a well-behaved lens](put-of-a-well-behaved-lens-satisfies-the-put-properties.md). Under (2), $\mathit{put}$ forms a well-behaved lens with some $\mathit{get}$ ([a source-stable, view-determining put has exactly one well-behaved get](source-stable-view-determining-put-has-a-unique-get.md)), and PutPut makes it very well behaved, which is (1). Conditions (2) and (3) are equivalent because their first parts are ([the equivalence of the two characterizations](put-characterization-by-surjectivity-injectivity-and-put-twice.md)) and both add PutPut.

## Remarks

The source's claims beyond the statement above. "PutTwice is weaker than PutPut, because it only requires source updates to be independent of previous updates that were using the same view. For example, the putChanges function defined below places the given view in the first component of the source and counts the number of changes in the second, which is anologous to counting how often a picture (in the first component) has been resized. It satisfies PutTwice but not PutPut." (Section 3). "So, although putChanges forms a well-behaved lens with getFirst it cannot be part of a very well-behaved one." (Section 3, with $\mathit{putChanges}\,(x, c)\,v = (v, c)$ if $x = v$ and $(v, c + 1)$ otherwise).

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Properties of a put function](properties-of-put-functions.md)

## Proof depends on

- [The put function of a well-behaved lens satisfies the five properties of a put function](put-of-a-well-behaved-lens-satisfies-the-put-properties.md)
- [A source-stable, view-determining put function has exactly one well-behaved get](source-stable-view-determining-put-has-a-unique-get.md)
- [SourceStability and ViewDetermination are equivalent to PutSurjectivity, PutInjectivity and PutTwice](put-characterization-by-surjectivity-injectivity-and-put-twice.md)

## Sources

- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223](https://doi.org/10.1007/978-3-319-19797-5_10): Section 5, the paragraph after the proof of Theorem 2 ("By incorporating PutPut into each of the conjunctions describing well-behaved put functions, we can also characterize very well-behaved lenses based on put."); Section 3 (the putChanges example)
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223, authors' copy — readable copy](https://zhenjiang888.github.io/pub/mpc15.pdf)
