# A generating semiring approximates measurable sets in measure

Let \(\mu\) be a finite measure on \((\Omega,\Sigma)\), and let a semiring of sets \(\mathcal C\) generate \(\Sigma\). Assume some countable subfamily of \(\mathcal C\) covers \(\Omega\) up to a \(\mu\)-null complement. For every measurable \(S\) and every \(\varepsilon\in(0,\infty]\), there is a finite union \(B\) of members of \(\mathcal C\) such that \(\mu(B\mathbin{\triangle} S)<\varepsilon\).

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Generating-algebra approximation in conditional expectations and associated measures
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/MeasuredSets.lean#L167).
