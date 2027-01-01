# Saddle summary of a contact map

Let $A$ be a real contact matrix over genomic bins, $V$ the set of valid bins and $\tilde A$ the
[observed-over-expected map](observed-over-expected-map.md). Assign each bin to a class, for example
by quantiles of a [compartment profile](phased-compartment-profile.md); any assignment is allowed.
The *saddle summary* is the matrix indexed by pairs of classes with entries

$$S_{pq} = \operatorname{mean}\{\tilde A_{ij} : i \in p,\ j \in q\},$$

where $S_{pq} = 0$ if the class $p$ or the class $q$ is empty. With classes $1, \dots, Q$ it is a
$Q \times Q$ matrix. The mean runs over all bins of the two classes, valid or not, so bins to be
left out, such as filtered bins, are given a class of their own.

## Sources

- Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna, A. Goloborodko,
  M. Imakaev, B. A. Oksuz, S. V. Venev, Y. Xiao, et al., "Cooltools: enabling high-resolution Hi-C
  analysis in Python", PLoS Computational Biology 20 (2024) e1012067, Results,
  "Pairwise class-averaging & saddles", <https://doi.org/10.1371/journal.pcbi.1012067> (PMC11098495).
