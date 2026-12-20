# Static and dynamic typing in the GTLC

For a closed, fully annotated term with distinct application labels, the STLC assigns a static type $T$ if and only if the GTLC assigns it $T$. An unannotated program, by contrast, need not pass gradual type checking: the types of its constants still matter.

- [Fully annotated GTLC terms](fully-annotated-terms.md)
- [Simple typing for the GTLC's static fragment](simple-typing.md)
- [Typing equivalence on fully annotated terms](static-typing-equivalence.md)
- [The GTLC rejects an integer increment applied to true](increment-applied-to-true.md)

Siek, Vitousek, Cimini and Boyland also compare evaluation at the two extremes. Theorem 1(2) compares evaluation of a fully annotated program in the simply typed calculus and in the GTLC, writing the same value on both sides. In §4.1 the authors describe an encoding of dynamically typed terms that casts constants to the unknown type. Theorem 2(1) gives the encoded term type $?$, and Theorem 2(2) compares its evaluation with that of the original, writing the same result on both sides. The paper defines GTLC evaluation by [cast insertion and reduction](../cast-calculus-and-cast-insertion.md).

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, [“Refined Criteria for Gradual Typing”](https://doi.org/10.4230/LIPIcs.SNAPL.2015.274), SNAPL 2015, §2.1 (p. 276), §3 (Figures 3–4, pp. 280–281) and §4.1 (Theorems 1–2 and the example between them, p. 282).
