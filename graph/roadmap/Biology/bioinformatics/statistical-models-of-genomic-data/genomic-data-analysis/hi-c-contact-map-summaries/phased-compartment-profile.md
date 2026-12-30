# Phased cis compartment profile

Let $A$ be a real contact matrix over the genomic bins of a chromosome, $V$ the set of valid bins
and $\tilde A$ the [observed-over-expected map](observed-over-expected-map.md). Let $g$ be a phasing
track, a real number for each bin, such as its GC content. For vectors $v, w$ over the bins, let
$\bar v$ be the mean of $v$ over $V$ (with $\bar v = 0$ if $V$ is empty), and set

$$\langle v, w \rangle_V = \sum_{i \in V} (v_i - \bar v)(w_i - \bar w), \qquad
\rho(v, w) = \frac{\langle v, w \rangle_V}{\sqrt{\langle v, v \rangle_V}\, \sqrt{\langle w, w \rangle_V}},$$

the [sample correlation](../../../../../LinearAlgebra/special-matrices/toeplitz-block-and-offset-diagonal-means-sample-correlation/block-and-offset-diagonal-means/set-correlation.md) over the valid bins, which is $0$ when the
denominator is $0$.

Let $u_1, \dots, u_m$ be a finite family of vectors over the bins, such as the leading eigenvectors
of $\tilde A$. A vector $x$ is the *cis compartment profile* selected from the family by $g$ if:

- every $u_k$ is a nonzero eigenvector of $\tilde A$ with a real eigenvalue;
- for some $k$ with $\lvert \rho(u_l, g) \rvert \le \lvert \rho(u_k, g) \rvert$ for all $l$, the
  vector $x$ is $u_k$ if $\langle u_k, g \rangle_V \ge 0$ and $-u_k$ otherwise.

So $g$ fixes both which eigenvector is taken and [its sign](../../../../../LinearAlgebra/special-matrices/toeplitz-block-and-offset-diagonal-means-sample-correlation/block-and-offset-diagonal-means/phase-by.md). For $m = 1$ only the sign
is left to fix. When several members attain the largest absolute correlation, each of them gives a
profile, so $x$ need not be unique. An empty family has no profile.

## Sources

- Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna, A. Goloborodko,
  M. Imakaev, B. A. Oksuz, S. V. Venev, Y. Xiao, et al., "Cooltools: enabling high-resolution Hi-C
  analysis in Python", PLoS Computational Biology 20 (2024) e1012067, Results,
  "Compartmentalization", <https://doi.org/10.1371/journal.pcbi.1012067> (PMC11098495).
