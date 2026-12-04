# First-exit stopped martingales are uniformly integrable

Let (\(M_{n}\)) be an \(L^1\)-bounded real or complex Banach-valued martingale on a probability space and \(t\) > 0. For \(T\)=\(\inf\){\(n\): \(\lVert M_{n}\rVert\) > \(t\)}, with \(\inf\) empty=∞, (\(M_{n min T}\)) is uniformly integrable. Moreover \(E(\lVert M_{T}\rVert 1_{T finite})\) ≤ \(\sup_{n}\) E\(\lVert M_{n}\rVert\), with \(M_{T}\) set to zero on \(T\)=∞.

## Proof outline

Sum the submartingale inequalities on the events \(T\)=\(k\). The entire stopped process is dominated by \(\lVert M_{T}\rVert\)1_(\(T\) finite)+\(t\), which is integrable.

## Depends on

- [Bochner-valued martingales](bochner-martingale.md)
- [Uniform integrability for Banach-valued families](uniform-integrability-norms.md)

## Proof depends on

- [Conditional expectation contracts Bochner Lp](../conditional-expectation/conditional-expectation-contraction.md)
- [Stopping a discrete Bochner martingale preserves the martingale property](stopped-bochner-martingale.md)
- [Bochner set integrals are uniformly small on sets of small measure](../../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/density-support/absolute-continuity-set-integrals.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Lemma 1.16 and full proof
