# Minimal polynomial of an algebraic element

Let $E$ be a field extension of a field $k$ and let $\alpha \in E$ be algebraic over $k$. The *minimal polynomial* of $\alpha$ over $k$ is the monic polynomial of smallest degree in $k[x]$ that has $\alpha$ as a root.

## Remarks

The credited Mathlib declaration is defined for an element $x$ of any algebra over a commutative ring $A$: a monic polynomial of smallest degree with $x$ as a root when $x$ is integral over $A$, and $0$ otherwise. Over a field the minimal polynomial generates the ideal of polynomials vanishing at $\alpha$, the kernel of $k[x] \to E$, $x \mapsto \alpha$ ([`minpoly.ker_aeval_eq_span_minpoly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Field.lean#L127 "minpoly.ker_aeval_eq_span_minpoly")); this is how the Stacks Project introduces it (Tag 09GL).

## Sources

- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (compiled 14 July 2026), Chapter 9 (Fields), Section 9.9 (Minimal polynomials), the paragraph opening the section, Tag 09GL, <https://stacks.math.columbia.edu/tag/09GL>, and Definition 9.9.1, Tag 09GM, <https://stacks.math.columbia.edu/tag/09GM>.
- J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>: Chapter 1, section "Algebraic and transcendental elements", p. 18 (Case 2), which defines the minimal polynomial as the monic generator of the kernel of evaluation for an integral domain containing the base field.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`minpoly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Basic.lean#L40 "minpoly").
