# In a well-behaved lens the put function determines get

A put function belongs to at most one well-behaved lens, and it belongs to one exactly when every source is fixed by some update and the update's result determines the view used.

Work with total functions $\mathit{put} : S \to V \to S$ on a set $S$ of sources and $V$ of views. Consider the properties

- **SourceStability**: for every $s$ there is $v$ with $\mathit{put}\,s\,v = s$;
- **ViewDetermination**: $\mathit{put}\,s\,v = \mathit{put}\,s'\,v'$ implies $v = v'$;
- **PutSurjectivity**: for every $s$ there are $s', v$ with $\mathit{put}\,s'\,v = s$;
- **PutInjectivity**: for every $s$, $\mathit{put}\,s$ is injective;
- **PutTwice**: $\mathit{put}\,(\mathit{put}\,s\,v)\,v = \mathit{put}\,s\,v$.

**Necessity.** The put function of every well-behaved lens (GetPut and PutGet) satisfies all five: GetPut gives SourceStability with $v = \mathit{get}\,s$, PutGet gives ViewDetermination by applying $\mathit{get}$ to both sides, and the two laws together give PutTwice.

**Theorem 1.** If $\mathit{put}$ satisfies SourceStability and ViewDetermination, there is a unique $\mathit{get}$ such that $(\mathit{get}, \mathit{put})$ is a well-behaved lens; namely $\mathit{get}\,s$ is the unique $v$ with $\mathit{put}\,s\,v = s$. Uniqueness: if $\mathit{get}_1$ and $\mathit{get}_2$ both work, then $\mathit{get}_1\,s = \mathit{get}_1(\mathit{put}\,s\,(\mathit{get}_2\,s)) = \mathit{get}_2\,s$.

**Theorem 2.** For any $\mathit{put}$, SourceStability $\wedge$ ViewDetermination holds if and only if PutSurjectivity $\wedge$ PutInjectivity $\wedge$ PutTwice holds. Adding PutPut to either side characterizes the put functions of very well-behaved lenses.

The weaker properties do not suffice alone: $\mathit{put}\,(x, y)\,v = (v, x)$ is surjective but not source-stable ($(1,2)$ is never fixed), and $\mathit{put}\,m\,n = m + n$ on numbers is injective in $n$ for each $m$ but violates ViewDetermination ($2 + 3 = 1 + 4$); neither is the put of a well-behaved lens. Conversely, get does not determine put: on pairs of positive reals, $\mathit{get}\,(x, y) = x$ is well behaved both with $\mathit{put}\,(x, y)\,v = (v, y)$ and with $\mathit{put}\,(x, y)\,v = (v, v y / x)$. The counter-carrying $\mathit{put}\,(x, c)\,v = (v, \text{if } x = v \text{ then } c \text{ else } c + 1)$ satisfies PutTwice but not PutPut.

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Proof depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Expansion

- Proposition 1: GetPut implies SourceStability; PutGet implies ViewDetermination; together they imply PutTwice.
- Theorem 1 existence: define get s as the unique fixing view and check GetPut and PutGet.
- Theorem 2, direction 2 implies 1: SourceStability from PutSurjectivity and PutTwice; ViewDetermination from PutInjectivity and PutTwice.

## Sources

- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223](https://doi.org/10.1007/978-3-319-19797-5_10): Section 1, Example 1 (two puts for one get); Section 3 (SourceStability, PutSurjectivity, ViewDetermination, PutInjectivity, PutTwice, the putShift, putSum and putChanges examples) and Proposition 1; Section 4, Theorem 1 with proof; Section 5, Theorem 2 with proof and the remark adding PutPut
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223, authors' copy — readable copy](https://zhenjiang888.github.io/pub/mpc15.pdf)
