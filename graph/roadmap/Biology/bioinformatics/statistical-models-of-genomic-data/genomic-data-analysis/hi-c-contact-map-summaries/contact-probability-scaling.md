# Contact-probability scaling

Let $A = (A_{ij})$ be a real contact matrix (balanced or raw) over the genomic bins
$0, \dots, n - 1$ of a region, and let $V$ be the set of valid (unfiltered) bins. Contact matrices
are symmetric, but the definition does not need this. For a separation $s \ge 0$ in bins, the
*expected contact frequency* (contact-probability scaling) is the mean over valid pairs at that
separation,

$$P(s) = \frac{1}{\#\{(i,j) : i, j \in V,\ j - i = s\}} \sum_{\substack{i,j \in V\\ j-i = s}} A_{ij},$$

with $P(s) = 0$ when no valid pair has separation $s$.

## Sources

- Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna, A. Goloborodko,
  M. Imakaev, B. A. Oksuz, S. V. Venev, Y. Xiao, et al., "Cooltools: enabling high-resolution Hi-C
  analysis in Python", PLoS Computational Biology 20 (2024) e1012067, Results,
  "Contacts-vs-distance & expected", <https://doi.org/10.1371/journal.pcbi.1012067> (PMC11098495).
