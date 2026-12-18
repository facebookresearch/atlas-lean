# Weight of a logistic boosting step

For a real number $F$,

`workingWeight F` is $\sigma(F)\,(1 - \sigma(F))$, where $\sigma(F) = 1 / (1 + \exp(-F))$.

## Sources

- R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score method boosted by non-additive models*, Nature Communications 15 (2024) 4433 (the published version, read on PubMed Central, PMC11522481), Methods, Algorithm 1, Eq. (1), the sample weight $w_{t,i}$ with $F = F_t(x_i)$.
