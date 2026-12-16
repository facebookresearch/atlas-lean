# Row-normalized random weights

For raw weights `x : Fin n × Fin n → ℝ`, the matrix with
$w_{ij} = x_{ij} / \sum_{k \ne i} x_{ik}$ for $i \ne j$ and $w_{ii} = 0$, except that a row with
$\sum_{k \ne i} x_{ik} = 0$ has $w_{ii} = 1$ and $w_{ij} = 0$ for $j \ne i$; the diagonal raw
weights $x_{ii}$ are not used, and $x / 0$ is read as $0$.

## Sources

- introduced here, for the row-normalized weights of B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, Section 2, eqs. (2.11)–(2.12) and Definition 2.4 (the version read: the Supplementary Information file of the published article), which are stated there for nonnegative raw weights with zero diagonal.
