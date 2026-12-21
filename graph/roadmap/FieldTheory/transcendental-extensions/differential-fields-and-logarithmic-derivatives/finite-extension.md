# A derivation extends uniquely to a finite extension in characteristic zero

Let $F$ be a field of characteristic zero, let $D:F\to F$ be a derivation, and let $K$ be a field extension of $F$ with $[K:F]<\infty$. There exists exactly one derivation $\widetilde D:K\to K$ compatible with the given one: if $i:F\to K$ is the structure map, then $\widetilde D(i(a))=i(D(a))$ for every $a\in F$.

## Sources

- R. C. Churchill, [*Liouville’s Theorem on Integration in Terms of Elementary Functions*](https://ksda.ccny.cuny.edu/PostedPapers/liouv06.pdf), corrected and extended September 2006 version, Theorem 3.4(a),(c), p. 17, for algebraic extensions in characteristic zero; the pinned construction is for finite degree.
- Keith Conrad, [*Separability II*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable2.pdf), PDF of 21 March 2025, Theorem 1.5, p. 1, and its proof in §4, pp. 4–5, for the separability criterion for finite extensions.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Differential.uniqueDifferentialAlgebraFiniteDimensional](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Differential/Basic.lean#L160 "Differential.uniqueDifferentialAlgebraFiniteDimensional").
