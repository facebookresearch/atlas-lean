# Adjacent Enflo block trace comparison

For the glued Enflo space $B$ and a bounded finite-expansion operator $T:B\to B$, the paired incidence blocks obey $|\operatorname{tr}_{N_{m,j}}(T)-\operatorname{tr}_{M_{m+1,j}}(T)|\le 4\|T\|/n_{m+1}$.

## Proof sketch

Truncate T to the selected two character levels; restriction to their selected block preserves the relevant coefficients. Apply the finite Walsh orbit trace test. That local image is bounded by||T|| times the global norm of the lifted test, and the local-to-global bound supplies the factor2.

## Depends on

- [Admissible Enflo incidence data](enflo-incidence-data.md)
- [Enflo's normalized diagonal trace](../../tensor-trace-obstructions/enflo-normalized-diagonal-trace.md)
- [The glued Enflo Banach space](enflo-glued-space.md)

## Proof depends on

- [A finite Walsh trace test](../walsh-estimates/enflo-walsh-trace-test.md)
- [Local Walsh tests have controlled global norm](enflo-local-orbit-norm-bound.md)

## Sources

- P. Enflo, [A counterexample to the approximation problem in Banach spaces](https://doi.org/10.1007/BF02392270), *Acta Mathematica* 130 (1973), 309–317, Lemma 7, pp. 315–316.
