# Transfer a Bochner density across scalar Radon–Nikodym control

Let \(\nu\) be a \(\sigma\)-finite measure with a Lebesgue decomposition relative to \(\mu\), and suppose \(\nu\ll\mu\). Let \(E\) be a real normed space and \(f:\Omega\to E\) Bochner integrable with respect to \(\nu\). Then the \(\mu\)-density vector measure of \(x\mapsto r(x)f(x)\) equals the \(\nu\)-density vector measure of \(f\), where \(r(x)\) is the real value of the canonical Radon–Nikodym derivative \((d\nu/d\mu)(x)\), with \(\infty\) converted to zero.

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Theorem 2.3 normalization; native withDensity-rnDeriv composition
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.withDensityᵥ_rnDeriv_smul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Decomposition/RadonNikodym.lean#L57).
