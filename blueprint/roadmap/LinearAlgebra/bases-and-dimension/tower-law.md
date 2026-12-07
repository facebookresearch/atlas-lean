# Tower law for degrees of field extensions

For fields $F \subseteq K \subseteq L$ with $L/F$ finite, the degree of $L$ over $F$ is the product of the degrees in
the tower: $[L : F] = [L : K]\,[K : F]$, where $[L : F]$ denotes the dimension of $L$ as an $F$-vector space. Milne's
Proposition 1.20 also states that $L/F$ is finite exactly when both $L/K$ and $K/F$ are finite; that equivalence
is not part of the Mathlib statement below.

Mathlib proves the product formula, for natural-number ranks, in a more general setting. Let $F$ and $K$ be
semirings satisfying the strong rank condition, let $K$ be an $F$-module and $A$ a $K$-module that is also an
$F$-module, compatibly in the sense that $(a \cdot k) \cdot v = a \cdot (k \cdot v)$ for $a \in F$, $k \in K$ and $v \in A$, and suppose that $K$
is free as an $F$-module and $A$ is free as a $K$-module. Then
$\operatorname{finrank}_F K \cdot \operatorname{finrank}_K A = \operatorname{finrank}_F A$. Here
$\operatorname{finrank}$ is the dimension of a free module of finite rank and is $0$ by convention for a
module of infinite rank. Every nonzero commutative ring satisfies the strong rank condition and every vector
space over a field is free, so the statement applies to every tower of fields $F \subseteq K \subseteq L$
with $A = L$. Under the convention, an infinite extension $L/F$ gives $0$ on both sides, since then $L/K$ or
$K/F$ is infinite.

## Sources

- J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>: Chapter 1, section "Extensions", Proposition 1.20 (multiplicativity of degrees), for the product formula and the finiteness equivalence.
- The Stacks Project Authors, *The Stacks Project*, version a04446e (28 July 2026), Lemma 9.7.7 (Multiplicativity), Tag 09G9, <https://stacks.math.columbia.edu/tag/09G9>.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the product formula for the natural-number ranks of free modules: [`Module.finrank_mul_finrank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Free.lean#L75 "Module.finrank_mul_finrank").
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the dimension of a module, zero for infinite rank: [`Module.finrank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Finrank.lean#L61 "Module.finrank").
