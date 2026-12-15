# Transitions

The **transitions** out of a state `x` of the nested Kingman coalescent with gene
coalescence rate `c`, each with its rate, one entry per transition:

* for each pair of species (an entry `p` of `x.counts.powersetCard 2`), their merger into one
  species carrying the gene lineages of both, at rate `λ_{s,2}`, the rate at which a given pair
  of the `s` blocks of Kingman's coalescent (the Λ-coalescent with `Λ = δ₀`) merges, which
  is `1` (`LambdaCoalescent.mergerRate_dirac_zero`);
* for each species, carrying `a` gene lineages, the merger of two of them, which leaves `a - 1`,
  at rate `c λ_a`, where `λ_a` is the total merger rate of `a` blocks in Kingman's coalescent,
  `a.choose 2` (`LambdaCoalescent.totalMergerRate_dirac_zero`).

(Lambert and Schertzer 2020, §1.1.)
