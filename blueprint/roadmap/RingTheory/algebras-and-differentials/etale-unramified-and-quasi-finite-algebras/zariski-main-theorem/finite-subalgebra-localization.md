# The finite-subalgebra algebraic Zariski-main theorem

Let R→S be a finite-type homomorphism of commutative rings and q a prime of S whose local fiber S_q⊗_R kappa(q∩R) is finite-dimensional over kappa(q∩R). There are an R-subalgebra S0⊂S finite as an R-module and r∈S0, r not in q, such that S0[1/r]→S[1/r] is an isomorphism.

## Proof sketch

The algebraic Zariski-main property gives an integral r outside q for which multiplying each finite algebra generator by a sufficiently high power of r makes it integral over R. Adjoin those finitely many scaled generators and r. This algebra is finite as an R-module. The inclusion gives an injective localization map, while the scaled generator formulas and $r^{-1}$ give surjectivity.

## Sources

- Mathlib, Algebraic Zariski’s Main Theorem, pinned commit fc4f59e — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e/Mathlib/RingTheory/ZariskisMainTheorem.lean), Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective, lines706–711 and proof669–705; the exact weak local-fiber input is defined in Mathlib.RingTheory.QuasiFinite.Weakly and is equivalent to the usual isolated-fiber condition for finite-type algebras.
