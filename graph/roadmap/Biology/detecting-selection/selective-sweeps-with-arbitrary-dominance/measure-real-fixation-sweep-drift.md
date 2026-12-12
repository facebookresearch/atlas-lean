# Fixation probability of the sweep diffusion with dominance

**Fixation probability of the sweep diffusion with dominance** (Kimura). For all real `α`,
`h` and `x`, every sample space `Ω`, filtration `ℱ`, probability measure `μ` and process `X`
solving the martingale problem `IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X` with
`X 0 = x` almost surely, the probability that `X` is eventually at `1` is
`fixationProb (sweepDrift α h) (fun x => x * (1 - x)) x`, which is the scale ratio
`S(x) / S(1)` of `fixationProb_sweepDrift`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, equation (6.2); M. Kimura, *On the probability of fixation of mutant genes in a population*, Genetics 47 (1962) 713–719.
