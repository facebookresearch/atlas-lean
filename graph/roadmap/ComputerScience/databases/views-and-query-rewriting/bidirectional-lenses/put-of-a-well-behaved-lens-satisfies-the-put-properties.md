# The put function of a well-behaved lens satisfies SourceStability, ViewDetermination and PutTwice

Every update function of a well-behaved lens satisfies the five properties of a put function.

Let $S$ and $V$ be sets, and let $\mathit{get} : S \to V$ and $\mathit{put} : S \to V \to S$ be total functions forming a [well-behaved lens](well-behaved-and-very-well-behaved-lenses.md):

$$
\mathit{put}\,s\,(\mathit{get}\,s) = s \quad (s \in S) \qquad \text{(GetPut)}
$$

$$
\mathit{get}\,(\mathit{put}\,s\,v) = v \quad (s \in S,\ v \in V) \qquad \text{(PutGet)}
$$

Then $\mathit{put}$ satisfies SourceStability, ViewDetermination, PutSurjectivity, PutInjectivity and PutTwice ([properties of a put function](properties-of-put-functions.md)).

## Proof sketch

GetPut gives SourceStability, with $v = \mathit{get}\,s$, and SourceStability gives PutSurjectivity with $s' = s$. If $\mathit{put}\,s\,v = \mathit{put}\,s'\,v'$, applying $\mathit{get}$ to both sides and using PutGet gives $v = v'$; this is ViewDetermination, which gives PutInjectivity with $s' = s$. Finally, by PutGet and then GetPut,

$$
\mathit{put}\,(\mathit{put}\,s\,v)\,v = \mathit{put}\,(\mathit{put}\,s\,v)\,\bigl(\mathit{get}\,(\mathit{put}\,s\,v)\bigr) = \mathit{put}\,s\,v,
$$

which is PutTwice.

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Properties of a put function](properties-of-put-functions.md)

## Proof depends on

None.

## Sources

- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223](https://doi.org/10.1007/978-3-319-19797-5_10): Section 3, the proofs that GetPut implies SourceStability, that PutGet implies ViewDetermination and that PutGet and GetPut together imply PutTwice, and Proposition 1
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223, authors' copy — readable copy](https://zhenjiang888.github.io/pub/mpc15.pdf)
