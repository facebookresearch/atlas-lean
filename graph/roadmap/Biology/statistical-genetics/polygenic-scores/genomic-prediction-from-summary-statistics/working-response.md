# Working response of a logistic boosting step

For real numbers $y$ and $F$,

`workingResponse y F` is $1 / \sigma(F)$ if $y = 1$, and $-1 / (1 - \sigma(F))$ otherwise,

where $\sigma(F) = 1 / (1 + \exp(-F))$.

## Sources

- introduced here, for the sample working response $z_{t,i}$ of R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score method boosted by non-additive models*, Nature Communications 15 (2024) 4433 (the published version, read on PubMed Central, PMC11522481), Methods, Algorithm 1, Eq. (1), which is stated there for the disease status $y_i \in \{+1, -1\}$ of individual $i$ and $F = F_t(x_i)$.
