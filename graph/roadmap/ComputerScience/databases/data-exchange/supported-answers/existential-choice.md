# Existential choices for frontier tuples

Write a tuple-generating dependency $\rho$ as

$$
\forall\bar x\,\forall\bar y\;\bigl(\varphi(\bar x,\bar y)\to\exists\bar z\,\psi(\bar y,\bar z)\bigr).
$$

Here $\bar y$ lists the frontier variables, those occurring in both body and head; $\bar z$ lists the existential variables. An *existential choice* $\gamma$ assigns to each $\rho$ and each tuple $\bar t$ of constants of length $|\bar y|$ a set $\gamma(\rho,\bar t)$ of pairs $(z,c)$: for each existential variable $z$ there is exactly one such pair, and $c$ is a constant. The choice depends on the frontier tuple, not on the values of the body-only variables $\bar x$. If there are no existential variables the set of pairs is empty.

## Depends on

- [Tuple-generating dependencies](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Proof depends on

None.

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, [“Querying Data Exchange Settings Beyond Positive Queries”](https://doi.org/10.1017/S1471068423000339), *Theory and Practice of Logic Programming* **24** (2024), §2, p. 253 (frontier), and §3, Definition 1, p. 255.
