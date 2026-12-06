# Mean and variance of the sweep duration as Green integrals

For `α > 0` and
`h ∈ [0, 1]`, every sample space `Ω`, filtration `ℱ`, probability measure `μ` and process `X`
solving the martingale problem `IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X`
of the sweep diffusion conditioned to fix, with `X 0 = 0` almost surely, the fixation time
`T* = fixationTime X` is square integrable, `E[T*] = sweepMeanTime α h` and
`V[T*] = sweepTimeVariance α h`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, equations (6.3) and (6.4).
