# Time likelihood

For a finite index type, rates `Θ` and inter-event spacings `d : ι → ℕ`,
the product over `j` of the probability `(poissonMeasure (1 / Θ j).toNNReal).real {d j}` that a
Poisson variable with mean `(1 / Θ j).toNNReal` equals `d j`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (4) (derived: integer spacings).
