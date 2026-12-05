# Upward conditional expectations converge in L1

Let \(E\) be a real or complex Banach space and \((\mathcal A_n)\) an increasing filtration on a probability space \((\Omega,\mathcal A,P)\). Set \(\mathcal A_\infty=\sigma(\bigcup_n\mathcal A_n)\). For every Bochner-integrable \(f\), the conditional expectations \(\mathbb E_P[f\mid\mathcal A_n]\) converge in \(L^1(P;E)\) to \(\mathbb E_P[f\mid\mathcal A_\infty]\).

## Proof outline

Functions measurable at one finite stage are dense in \(L^1(\mathcal A_\infty)\). Contractivity and the tower identity transfer this approximation to the sequence.

## Depends on

- [Conditional expectation of Bochner integrable functions](../conditional-expectation/bochner-conditional-expectation.md)
- [The space $L^p$ of a measure](../../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Conditional expectation contracts Bochner Lp](../conditional-expectation/conditional-expectation-contraction.md)
- [A generating semiring approximates measurable sets in measure](../../martingale-bushes/finite-measure-algebra-approximation.md)
- [Set integrals characterize Bochner conditional expectation](../conditional-expectation/bochner-conditional-expectation-characterization.md)
- [Simple Bochner functions are dense in finite-exponent Lp](../../lp-duality/bochner-lp-simple-density.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Theorem 1.5, p=1
