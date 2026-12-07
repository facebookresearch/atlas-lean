# Expected P(s) and observed-over-expected map

This page fixes how the average decay of Hi-C contact frequency with genomic separation is measured from the valid bins of a region, how its local slope is read off, and how a contact matrix is normalized by that decay.

Let $A = (A_{ij})$ be a symmetric (balanced or raw) contact matrix over genomic bins of a region, with the bins numbered in order along the region, and let $V$ be the set of valid (unfiltered) bins. For a finite set $X$, $\#X$ is the number of its elements.

**Definition.** For a separation $s \ge 0$ in bins, the expected contact frequency (contact-probability scaling) is the mean over valid pairs at that separation,
$$P(s) = \frac{1}{\#\{(i,j) : i, j \in V,\ j - i = s\}} \sum_{\substack{i,j \in V\\ j-i = s}} A_{ij},$$
and its local slope on log–log axes is $\dfrac{d \log P}{d \log s}$, estimated after smoothing $P(s)$ in log space. The observed-over-expected map is
$$\tilde A_{ij} = \frac{A_{ij}}{P(|i - j|)} .$$

## Expansion

Contact frequency falls steeply with genomic separation because a chromosome is a long polymer; the slope of $P(s)$ at a given scale reflects folding at that scale and changes with the cell cycle and with loop-extruding complexes. Counting only valid pairs at each separation keeps filtered bins from biasing the mean. Dividing by $P(s)$ removes the polymer trend so that locus-specific features, notably the plaid pattern of active and inactive compartments, dominate the matrix.

## Sources

- Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna, A. Goloborodko,
  M. Imakaev, B. A. Oksuz, S. V. Venev, Y. Xiao, et al., "Cooltools: enabling high-resolution Hi-C
  analysis in Python", PLoS Computational Biology 20 (2024) e1012067, Results,
  "Contacts-vs-distance & expected", <https://doi.org/10.1371/journal.pcbi.1012067> (PMC11098495).
