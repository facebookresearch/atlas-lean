# Conditional norm-distance bounds force norm convergence in a separable dual

For a uniformly bounded martingale in a norm-separable dual \(X^{*}\), let \(F\) be its almost-sure weak-star limit. For every fixed a in \(X^{*}\), \(\lVert a-M_{n}\rVert\) ≤ \(E(\lVert a-F\rVert | A_{n})\) almost everywhere. Taking these inequalities on a countable norm-dense set gives \(M_{n}\) → \(F\) almost surely in norm.

## Proof outline

Apply the scalar uniformly integrable martingale representation theorem to each evaluation on a countable norming predual set. Commutation of set integration with evaluations and conditional-expectation uniqueness give \(M_{n}\)=\(E(F|A_{n})\) almost everywhere. Conditional Jensen gives the norm-distance inequality. Scalar upward convergence on a countable norm-dense set of dual vectors then gives norm convergence.

## Depends on

- [Bochner-valued martingales](../martingale-convergence/martingales/bochner-martingale.md)
- [Conditional expectation of Bochner integrable functions](../martingale-convergence/conditional-expectation/bochner-conditional-expectation.md)
- [Continuous dual of a topological module](../../../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [Bounded martingales in a separable dual have a measurable weak star limit](bounded-dual-martingale-weak-limit.md)
- [Conditional expectation contracts Bochner Lp](../martingale-convergence/conditional-expectation/conditional-expectation-contraction.md)
- [Upward conditional expectations converge almost surely in norm](../martingale-convergence/martingales/conditional-expectation-upward-norm.md)
- [Equivalent conditions for uniform integrability of a martingale](../../../../../../Probability/martingales/martingale-convergence-theorems/uniform-integrable-tfae-2.md)
- [Continuous linear maps commute with density measures](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/bochner-densities/bochner-density-linear-map.md)
- [Set integrals characterize Bochner conditional expectation](../martingale-convergence/conditional-expectation/bochner-conditional-expectation-characterization.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Corollary 2.11 norm convergence argument
