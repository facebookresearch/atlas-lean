# Martingale problem for the diffusion conditioned to explode

`Y` takes values in
`[0, ∞]`, has continuous paths, is adapted to `ℱ`, stays at `∞` once there, and for every
compactly supported `C²` function `f` the process `f̃ (Y t) - f̃ (Y 0) - ∫₀ᵗ (L f)~ (Y s) ds`
is an `ℱ`-martingale under `μ`, where `L f = y / 2 · f'' + explosionDrift · f'` is
`diffusionGenerator explosionDrift (fun y => y) f` and `~` is `extendTest`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Definition 6.1 and Remark 6.2; S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), Chapter 4.
