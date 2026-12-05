# First-exit stopped martingales are uniformly integrable

Let \((M_n)\) be an \(L^1\)-bounded martingale with values in a real or complex Banach space on a probability space, and let \(t>0\). For \(T=\inf\{n:\lVert M_n\rVert>t\}\), with \(\inf\varnothing=\infty\), the stopped process \((M_{\min(n,T)})\) is uniformly integrable. Moreover, \(\mathbb E_P[\lVert M_T\rVert\mathbf 1_{\{T<\infty\}}]\le\sup_n\mathbb E_P[\lVert M_n\rVert]\), where \(M_T\) is set to zero on \(\{T=\infty\}\).

## Proof outline

Sum the submartingale inequalities on the events \(\{T=k\}\). The norm of the entire stopped process is bounded by the integrable function \(\lVert M_T\rVert\mathbf 1_{\{T<\infty\}}+t\).

## Depends on

- [Bochner-valued martingales](bochner-martingale.md)
- [Uniform integrability of normed-group-valued families](uniform-integrability-norms.md)

## Proof depends on

- [Conditional expectation contracts Bochner Lp](../conditional-expectation/conditional-expectation-contraction.md)
- [Stopping a discrete Bochner martingale preserves the martingale property](stopped-bochner-martingale.md)
- [Bochner set integrals are uniformly small on sets of small measure](../../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/density-support/absolute-continuity-set-integrals.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Lemma 1.16 and full proof
