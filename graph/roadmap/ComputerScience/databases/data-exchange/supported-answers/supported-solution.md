# Supported solutions

Fix a data exchange setting $(S,T,\Sigma_{st},\Sigma_t)$ and a source database $I$. A finite target instance $J$ is a *supported solution* of $I$ if there exists an existential choice $\gamma$ for which both of the following hold:

1. $I\cup J$ satisfies $\Sigma_{st}^{\gamma}$ and $J$ satisfies $\Sigma_t^{\gamma}$.
2. No proper subset $J'\subsetneq J$ satisfies both requirements in place of $J$: either $I\cup J'$ fails a dependency in $\Sigma_{st}^{\gamma}$ or $J'$ fails one in $\Sigma_t^{\gamma}$.

The same $\gamma$ is used in both clauses. A supported solution contains no labeled nulls.

## Depends on

- [Data exchange settings](data-exchange-setting.md)
- [Coherent ground dependencies](coherent-grounding.md)

## Proof depends on

None.

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, [“Querying Data Exchange Settings Beyond Positive Queries”](https://doi.org/10.1017/S1471068423000339), *Theory and Practice of Logic Programming* **24** (2024), §3, Definition 3 and the observation immediately after it, p. 255.
