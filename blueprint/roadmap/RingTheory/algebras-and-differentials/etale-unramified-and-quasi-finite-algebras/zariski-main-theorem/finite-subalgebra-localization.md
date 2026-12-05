# The finite-subalgebra algebraic Zariski-main theorem

Let $R\to S$ be a finite-type homomorphism of commutative rings and $\mathfrak q$ a prime of $S$ whose local fiber $S_{\mathfrak q}\otimes_R\kappa(\mathfrak q\cap R)$ is finite-dimensional over $\kappa(\mathfrak q\cap R)$. There are an $R$-subalgebra $S_0\subset S$ finite as an $R$-module and $r\in S_0$ with $r\notin\mathfrak q$, such that $S_0[1/r]\to S[1/r]$ is an isomorphism.

## Proof sketch

The algebraic Zariski-main property gives an integral $r$ outside $\mathfrak q$ for which multiplying each finite algebra generator by a sufficiently high power of $r$ makes it integral over $R$. Adjoin those finitely many scaled generators and $r$. This algebra is finite as an $R$-module. The inclusion gives an injective localization map, while the scaled generator formulas and $r^{-1}$ give surjectivity.

## Sources

- Mathlib, Algebraic Zariski’s Main Theorem, pinned commit fc4f59e — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e/Mathlib/RingTheory/ZariskisMainTheorem.lean), `Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective`, lines 706–711, with the proof on lines 669–705; the weak local-fiber hypothesis is defined in `Mathlib.RingTheory.QuasiFinite.Weakly` and is equivalent to the usual isolated-fiber condition for finite-type algebras.
