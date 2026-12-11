# Log-rank statistic

Let $m$ patients be sorted by survival time with no ties, let
$c_j \in \{0, 1\}$ be the censoring indicator of patient $j$ ($c_j = 1$ when its death is
observed) and $x_j \in \{0, 1\}$ its population ($x_j = 1$ for the population $P_1$), and let
$m_1 = \sum_j x_j$. The log-rank statistic is

$$V(x, c) = \sum_{j=1}^m c_j \left(x_j - \frac{m_1 - \sum_{i=1}^{j-1} x_i}{m - j + 1}\right).$$

Here patient $j$ is `j : Fin m`, the source's patient $j + 1$, so its denominator is $m - j$,
at least $1$; no division by zero occurs. True is $1$ and false is $0$.

## Sources

- Altieri, Hansen and Vandin, *NoMAS: a computational approach to find mutated subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, Eq. (1).
