# Ridge landscape

For a genotype `x : Fin n → Bool`,
$\mathrm{ridge}\,x = \sum_i \prod_{j \le i} x_j$, with the allele $x_j$ read as $1$ for `true` and
$0$ for `false`.

## Sources

- introduced here, for the ridge function $f_{\mathrm{ridge}}(x) = \sum_{i=1}^n \prod_{j=1}^i x_j$ of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Methods, "Fitness landscapes"), which is stated there for bit strings $x \in \{0, 1\}^n$.
