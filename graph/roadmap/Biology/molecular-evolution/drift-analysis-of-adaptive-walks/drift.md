# Drift in fitness

For a population size $N$, a selection strength $\beta$, a fitness
function $f$ and a genotype $x$, $\mathrm{drift}\,N\,\beta\,f\,x = \sum_y P(x, y)\, f(y) - f(x)$,
where $P = \mathrm{weakMutationMatrix}\,N\,\beta\,f$.

## Sources

- introduced here, for the drift $\Delta(x)$ of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Methods, "Drift analysis"; Eqs. (6) and (7)), which is stated there as the expected progress of a step.
