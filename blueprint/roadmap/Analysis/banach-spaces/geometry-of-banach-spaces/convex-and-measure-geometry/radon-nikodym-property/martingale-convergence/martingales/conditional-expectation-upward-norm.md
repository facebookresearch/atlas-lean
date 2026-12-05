# Upward conditional expectations converge almost surely in norm

Let \(E\) be a real or complex Banach space and \((\mathcal A_n)\) an increasing filtration on a probability space with \(\mathcal A_\infty=\sigma(\bigcup_n\mathcal A_n)\). For every Bochner-integrable \(f\), the conditional expectations \(\mathbb E_P[f\mid\mathcal A_n]\) converge almost surely in norm to \(\mathbb E_P[f\mid\mathcal A_\infty]\). An \(L^1\)-convergent \(E\)-valued martingale equals the conditional expectations of its integrable limit and converges to that limit almost surely in norm.

## Proof outline

Apply the weak maximal bound to the differences from a late martingale term. Their \(L^1\) norms are small; the tail oscillation therefore vanishes almost surely. Completeness gives the norm limit.

## Depends on

- [Conditional expectation of Bochner integrable functions](../conditional-expectation/bochner-conditional-expectation.md)
- [Bochner-valued martingales](bochner-martingale.md)

## Proof depends on

- [Upward conditional expectations converge in L1](conditional-expectation-upward-l1.md)
- [Doob weak maximal bound for martingale norms](doob-norm-weak-maximal.md)
- [Set integrals characterize Bochner conditional expectation](../conditional-expectation/bochner-conditional-expectation-characterization.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Theorem 1.14 and full proof
