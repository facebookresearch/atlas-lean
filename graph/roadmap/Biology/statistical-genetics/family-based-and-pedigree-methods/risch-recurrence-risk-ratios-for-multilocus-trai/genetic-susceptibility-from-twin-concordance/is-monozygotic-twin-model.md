# Monozygotic twin model

The measure `μ` on `Ω` models a monozygotic twin pair drawn from
a population of finitely many genotypes `ι`, the genotype `i` having penetrance `xᵢ` for a
disease `D`: `g ω` is the genotype the two twins share, `A` is the event that the twin develops
`D` and `B` is the event that its co-twin does. The model asks that

* `μ` is a probability measure and the events `{g = i}`, `A` and `B` are measurable;
* the `n` genotypes are equally frequent, `μ(g = i) = 1 / n` for every `i`: monozygotic twinning
  being non-hereditary, a twin pair carries the population's genotype frequencies;
* each twin develops `D` with the penetrance of its genotype,
  `μ(A | g = i) = μ(B | g = i) = xᵢ` for every `i`;
* given the genotype, the outcomes of the two twins are independent: `A` and `B` are independent
  under the conditional probability `μ(· | g = i)` for every `i`.
