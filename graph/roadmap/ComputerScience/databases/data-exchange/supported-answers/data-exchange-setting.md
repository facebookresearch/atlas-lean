# Data exchange settings

A data exchange setting $(S,T,\Sigma_{st},\Sigma_t)$ consists of disjoint source and target relational schemas $S,T$ and two finite sets of dependencies. Each member of $\Sigma_{st}$ is a tuple-generating dependency with body over $S$ and head over $T$. The members of $\Sigma_t$ are tuple-generating or equality-generating dependencies over $T$. In a *TGD-only* setting, $\Sigma_t$ contains no equality-generating dependencies.

Each relation symbol has a fixed nonnegative arity. Constants, variables and labeled nulls come from pairwise disjoint countably infinite sets. An instance is a finite set of facts: relation atoms of the specified arities with no variables. A source instance is a database, so all its entries are constants; a target instance may also contain labeled nulls.

## Depends on

- [Tuple- and equality-generating dependencies](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Proof depends on

None.

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, [“Querying Data Exchange Settings Beyond Positive Queries”](https://doi.org/10.1017/S1471068423000339), *Theory and Practice of Logic Programming* **24** (2024), §2, pp. 253–254, “Basics,” “Dependencies” and “Data Exchange Settings.”
