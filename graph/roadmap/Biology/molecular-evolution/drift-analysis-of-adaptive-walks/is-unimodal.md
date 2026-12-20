# Unimodal fitness function

A fitness function `f : (Fin n → Bool) → ℝ` is unimodal when
every genotype below the maximum fitness has a single-site mutant of strictly higher fitness: if
$f(x) < f(y)$ for some $y$, then $f(x) < f(\mathrm{flipCoord}\,x\,i)$ for some site $i$.

## Sources

- introduced here, for the unimodal functions of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Results, "Adaptation in a general class of landscapes"), which are stated there as the functions with only one maximum, every genotype other than the peak having a mutational neighbour of higher fitness.
