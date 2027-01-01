# Moran process with environment-dependent fitness

A population of fixed size $N\ge 1$ occupies $N$ sites in $m$ environments. Each environment $i$ contains $N_i\ge 1$ sites, with $\sum_i N_i=N$, and carries two positive real reproductive rates: $a_i$ for mutants (type $A$) and $b_i$ for residents (type $B$). In each step a parent is chosen in proportion to its rate. Its offspring replaces the occupant of a uniformly chosen site, possibly the parent's own. The offspring inherits the parent's type but takes the rate of that type at its new site.

Fixation means that one type occupies every site. For a single mutant placed uniformly at random, the fixation probability depends on the paired rates at the sites, not just on the two distributions of rates. Neutrality compares this probability with that for a single resident among mutants.

- [Sites and paired rates in a Moran environment](environment.md)
- [Moran transitions with environment-dependent fitness](transition.md)
- [Exchanging mutant and resident rates](exchange-rates.md)
- [Mass function of mutant rates](mutant-mass.md)
- [Mass function of resident rates](resident-mass.md)
- [Mean mutant rate across sites](mean-mutant-rate.md)
- [Mean resident rate across sites](mean-resident-rate.md)
- [Fixation from one mutant in a given environment](fixation-by-environment.md)
- [Mutant fixation weighted by environment size](mutant-fixation.md)
- [Neutrality in a Moran environment](neutrality.md)
- [Neutrality as equality of fixation sums over starting sites](neutrality-by-starting-site.md)
- [Mutant counts follow the classical Moran process at homogeneous rates](homogeneous-mutant-count.md)
- [Fixation of a uniformly placed mutant at homogeneous rates](homogeneous-mutant-fixation.md)
- [Mutant fixation with two sites](two-site-mutant-fixation.md)
- [Fixation with two sites and the types exchanged](two-site-resident-fixation.md)
- [Neutrality with two sites](two-site-neutrality.md)
- [Equal mean rates neither imply nor follow from two-site neutrality](two-site-neutrality-and-means.md)

## Sources

- K. Kaveh, A. McAvoy, M. A. Nowak, "Environmental fitness heterogeneity in the Moran process", Royal Society Open Science (2019), <https://doi.org/10.1098/rsos.181661> (PMC6366185).
