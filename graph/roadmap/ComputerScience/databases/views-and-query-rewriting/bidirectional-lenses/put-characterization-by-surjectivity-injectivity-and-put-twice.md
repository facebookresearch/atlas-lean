# SourceStability and ViewDetermination are equivalent to PutSurjectivity, PutInjectivity and PutTwice

The conditions on a put function that characterize well-behaved lenses can be restated with surjectivity, injectivity and one law about repeated updates.

Let $S$ and $V$ be sets and let $\mathit{put} : S \to V \to S$ be a total function. Then $\mathit{put}$ satisfies SourceStability and ViewDetermination if and only if it satisfies PutSurjectivity, PutInjectivity and PutTwice ([properties of a put function](properties-of-put-functions.md)).

## Proof sketch

If $\mathit{put}$ satisfies SourceStability and ViewDetermination, it forms a well-behaved lens with some $\mathit{get}$ ([a source-stable, view-determining put has exactly one well-behaved get](source-stable-view-determining-put-has-a-unique-get.md)), so it satisfies all five properties ([the put function of a well-behaved lens satisfies them](put-of-a-well-behaved-lens-satisfies-the-put-properties.md)).

Conversely, assume PutSurjectivity, PutInjectivity and PutTwice. For $s \in S$, choose $s'$ and $v$ with $\mathit{put}\,s'\,v = s$; then PutTwice gives

$$
s = \mathit{put}\,s'\,v = \mathit{put}\,(\mathit{put}\,s'\,v)\,v = \mathit{put}\,s\,v,
$$

which is SourceStability. If $\mathit{put}\,s\,v = \mathit{put}\,s'\,v'$, write $t$ for this common value; PutTwice on each side gives $\mathit{put}\,t\,v = t = \mathit{put}\,t\,v'$, and injectivity of $\mathit{put}\,t$ gives $v = v'$, which is ViewDetermination.

## Remarks

The source's claims beyond the statement above. "Theorem 2 provides an alternative characterization of put functions that are part of well-behaved lenses. It shows how the PutTwice law closes the gap between the combination of SourceStability with ViewDetermination and the weaker combination of PutSurjectivity with PutInjectivity." (Section 5). "SourceStability is stronger than PutSurjectivity. For example, the putShift function defined below, which places the view in the first component of the source and moves the old first component to the second, satisfies the latter property but not the former, because there is no v such that putShift (1, 2) v = (1, 2)." (Section 3, with $\mathit{putShift}\,(x, y)\,v = (v, x)$). "ViewDetermination is stronger than PutInjectivity. For example, the putSum function defined below, which adds the source to the view to produce an updated source, satisfies the latter property but not the former, because putSum 2 3 = putSum 1 4 and 3 ≠ 4." (Section 3, with $\mathit{putSum}\,m\,n = m + n$).

## Depends on

- [Properties of a put function](properties-of-put-functions.md)

## Proof depends on

- [A source-stable, view-determining put function has exactly one well-behaved get](source-stable-view-determining-put-has-a-unique-get.md)
- [The put function of a well-behaved lens satisfies SourceStability, ViewDetermination and PutTwice](put-of-a-well-behaved-lens-satisfies-the-put-properties.md)

## Sources

- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223](https://doi.org/10.1007/978-3-319-19797-5_10): Section 5, Theorem 2 with its proof; Section 3 (the putShift and putSum examples)
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223, authors' copy — readable copy](https://zhenjiang888.github.io/pub/mpc15.pdf)
