# Martingale problem for a Wright–Fisher diffusion with drift `b`

`X` takes values in
`[0, 1]`, has continuous paths and is adapted to `ℱ`, and for every `C²` function `f` the
process `f (X t) - f (X 0) - ∫₀ᵗ (L f) (X s) ds` is an `ℱ`-martingale under `μ`, where
`L f = x (1 - x) / 2 · f'' + b · f'` is `diffusionGenerator b (fun x => x * (1 - x)) f`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Definition 2.1; S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), Chapters 4 and 10.
