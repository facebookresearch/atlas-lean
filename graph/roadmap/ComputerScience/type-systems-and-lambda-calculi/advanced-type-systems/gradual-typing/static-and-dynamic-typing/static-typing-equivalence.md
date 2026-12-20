# Typing equivalence on fully annotated terms

Let $e$ be a closed, fully annotated GTLC term with distinct source-position labels on its applications. Let $T$ be a static type, and use the same constant signature in both calculi. Then $e$ has type $T$ in the simply typed λ-calculus if and only if it has type $T$ in the gradually typed λ-calculus:

$$
\varnothing\vdash_S e:T \quad\Longleftrightarrow\quad \varnothing\vdash e:T.
$$

The judgment on the left ignores the application labels. Neither judgment assumes in advance that $e$ is well typed.

## Depends on

- [Fully annotated GTLC terms](fully-annotated-terms.md)
- [Simple typing for the GTLC's static fragment](simple-typing.md)
- [Static gradual types](../../../syntax-and-consistency-of-gradual-types/is-static.md)
- [The gradually typed λ-calculus](../the-gradually-typed-lambda-calculus.md)
- [Application labels](../../../syntax-and-consistency-of-gradual-types/labels.md)

## Proof depends on

- [Consistency is equality on static types](../../../syntax-and-consistency-of-gradual-types/iff-eq-of-static.md)
- [Matching an arrow](../../../syntax-and-consistency-of-gradual-types/fun-match-arr.md)

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, [“Refined Criteria for Gradual Typing”](https://doi.org/10.4230/LIPIcs.SNAPL.2015.274), SNAPL 2015, §3 (pp. 279–280, application labels and function matching in Figure 3) and §4.1, Theorem 1(1) (p. 282).
- J. G. Siek and W. Taha, [“Gradual Typing for Functional Languages”](https://www.schemeworkshop.org/2006/13-siek.pdf), Scheme and Functional Programming 2006, §2, Theorem 1 and its proof sketch (p. 83).
