# Integrals of support functions determine a measure

Let $Z$ be a finite set with $|Z| \ge 2$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and for a nonempty closed convex $A \subseteq \Delta(Z)$ let $\sigma_A(u) = \max_{p \in A} u \cdot p$ be its support function on $\mathcal U$.

**Lemma.** If $\nu$ and $\nu'$ are Borel probability measures on $\mathcal U$ with $\int \sigma_A\, d\nu = \int \sigma_A\, d\nu'$ for every nonempty closed convex $A \subseteq \Delta(Z)$, then $\nu = \nu'$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [A Lipschitz linear functional on support functions extends uniquely to all continuous functions](lipschitz-linear-functionals-on-support-functions-extend-uniquely.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)

The source's proof (Appendix C.3, Lemma 18, p. 300) extends the zero functional uniquely from support functions to $C(\mathcal U)$ via Lemma 8 (the [Lipschitz extension page](lipschitz-linear-functionals-on-support-functions-extend-uniquely.md)) and applies Aliprantis and Border, Theorem 14.1.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix C.3, Lemma 18 and its proof (p. 300). (not read; unverified)
