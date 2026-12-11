# The likelihood is the probability of the observed counts

For a finite type `ι` of
populations, maps `n k : ι → ℕ` and a real `θ > 0`, the product measure
`Measure.pi (fun i => alleleCountLaw θ (n i))` (independent populations) gives the count vector
`k` the probability `supplyLikelihood n k θ`.

## Sources

- Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating the supply rate of resistance mutations*, Equation (1).
