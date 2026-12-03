# Integrals of support functions determine a measure

Let $Z$ be a finite set with $|Z| \ge 2$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and for a nonempty closed convex $A \subseteq \Delta(Z)$ let $\sigma_A(u) = \max_{p \in A} u \cdot p$ be its support function on $\mathcal U$.

**Lemma.** If $\nu$ and $\nu'$ are Borel probability measures on $\mathcal U$ with $\int \sigma_A\, d\nu = \int \sigma_A\, d\nu'$ for every nonempty closed convex $A \subseteq \Delta(Z)$, then $\nu = \nu'$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Differences of support functions are dense](differences-of-support-functions-are-dense.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)

Proof, written here; the source's route differs.

- By linearity, $\int h\, d\nu = \int h\, d\nu'$ for every $h \in H^*$.
- For $f \in C(\mathcal U)$, take $h_n \in H^*$ with $\|h_n - f\|_\infty \to 0$. Since $\nu$ and $\nu'$ are probability measures, $|\int h_n\, d\nu - \int f\, d\nu| \le \|h_n - f\|_\infty$, and likewise for $\nu'$, so the integrals of $f$ agree.
- $\mathcal U$ is a compact metric space, so the measures are equal.
- The source instead extends the zero functional uniquely from support functions (its Lemma 8) and cites Aliprantis and Border, Theorem 14.1.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix C.3, Lemma 18 and its proof (p. 300).
