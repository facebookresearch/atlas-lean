# Observed-over-expected map

Let $A$ be a real contact matrix over genomic bins, $V$ the set of valid bins and $P$ the
[expected contact frequency](contact-probability-scaling.md). The *observed-over-expected map* is
the matrix over all bins, valid or not, with entries

$$\tilde A_{ij} = \frac{A_{ij}}{P(\lvert i - j \rvert)},$$

where $\tilde A_{ij} = 0$ if $P(\lvert i - j \rvert) = 0$.

## Sources

- Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna, A. Goloborodko,
  M. Imakaev, B. A. Oksuz, S. V. Venev, Y. Xiao, et al., "Cooltools: enabling high-resolution Hi-C
  analysis in Python", PLoS Computational Biology 20 (2024) e1012067, Results,
  "Compartmentalization", <https://doi.org/10.1371/journal.pcbi.1012067> (PMC11098495).
