# The naive cotangent complex of an ordinary ring map

For a map $R\to B$ of commutative rings, let $R[B]\to B$ be evaluation on the polynomial algebra with one variable $[b]$ for each $b\in B$, and let $I$ be its kernel. The naive cotangent complex $NL_{B/R}$ has $I/I^2$ in homological degree $1$, $B\otimes_{R[B]}\Omega_{R[B]/R}$ in degree $0$, and differential $[f]\mapsto 1\otimes df$.

## Depends on

- [Module of Kähler differentials](module-of-kahler-differentials.md)
- [The conormal differential exact sequence](conormal-differential-exact-sequence.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [canonical polynomial generators](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Extension/Generators.lean), `Algebra.Generators.self`; [the differential of the conormal model](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Extension/Cotangent/Basic.lean), `Algebra.Extension.cotangentComplex`.
- The Stacks Project, fixed revision a04446e (28 July 2026), Commutative Algebra — [source edition](https://github.com/stacks/stacks-project/blob/a04446e/algebra.tex), definition-naive-cotangent-complex and equation-canonical-presentation, in section-netherlander.
