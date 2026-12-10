# Algebraic element and algebraic extension

Let $E$ be a field extension of a field $F$. An element $\alpha \in E$ is *algebraic* over $F$ if $g(\alpha) = 0$ for
some nonzero polynomial $g \in F[X]$, and *transcendental* over $F$ otherwise. The extension is *algebraic*, and $E$ is
said to be algebraic over $F$, if every element of $E$ is algebraic over $F$; otherwise, that is, if some element of
$E$ is transcendental over $F$, the extension is *transcendental*.

## Remarks

The credited Mathlib declaration defines algebraic elements in the generality of an algebra $A$ over a commutative ring $R$: $x \in A$ is algebraic over $R$ if $p(x) = 0$ for some nonzero $p \in R[X]$. Mathlib defines transcendental elements and algebraic extensions from it.

## Sources

- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (compiled 14 July 2026), Chapter 9 (Fields), Definition 9.8.1, Tag 09GC, <https://stacks.math.columbia.edu/tag/09GC>.
- J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>: Chapter 1, section "Algebraic and transcendental elements", pp. 18–19, which defines algebraic and transcendental elements more generally for an integral domain containing $F$ as a subring, and algebraic and transcendental extensions on p. 19.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsAlgebraic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Defs.lean#L45 "IsAlgebraic").
