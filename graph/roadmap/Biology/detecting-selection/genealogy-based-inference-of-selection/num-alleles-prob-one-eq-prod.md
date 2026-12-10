# Single-origin probability as a product

For a real `θ > 0` and a natural number `n ≥ 1`,
`numAllelesProb θ n 1 = ∏_{i=1}^{n-1} i / (i + θ)`, the product running over `i ∈ [1, n)`. Here
`numAllelesProb θ n 1` is the total Ewens weight `ewensProb θ π` of the partitions `π` of `n` with
one part: the probability that all `n` sampled beneficial sequences descend from a single
mutational origin (a hard sweep in the sample).

## Sources

- Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, last paragraph, following Pennings and Hermisson (2006); the value of Ewens' formula at the partition with one part (Ewens 1972).
