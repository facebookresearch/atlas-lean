# Coherent ground dependencies

Let $\gamma$ be an existential choice and $\rho$ a tuple-generating dependency with body $\varphi$, head $\psi$, frontier $\bar y$ and existential variables $\bar z$. A mapping $h$ from **all** variables of $\rho$ to constants gives the ground implication $h(\varphi)\to h(\psi)$. This grounding is *coherent* with $\gamma$ if $(z,h(z))\in\gamma(\rho,h(\bar y))$ for every $z$ in $\bar z$.

For a set $\Sigma$ of tuple- and equality-generating dependencies, $\Sigma^\gamma$ keeps every equality-generating dependency unchanged and replaces each tuple-generating dependency by **all** its coherent ground versions. Even when $\Sigma$ is finite, $\Sigma^\gamma$ can be infinite.

## Depends on

- [Existential choices for frontier tuples](existential-choice.md)
- [Tuple- and equality-generating dependencies](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Proof depends on

None.

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, [“Querying Data Exchange Settings Beyond Positive Queries”](https://doi.org/10.1017/S1471068423000339), *Theory and Practice of Logic Programming* **24** (2024), §3, p. 255, ground versions, Definition 2, and the definition of $\Sigma^\gamma$ following it.
