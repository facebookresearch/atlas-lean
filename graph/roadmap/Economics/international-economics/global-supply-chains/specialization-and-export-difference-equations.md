# Difference equations for the pattern of vertical specialization

In the model of the page [free trade equilibrium with sequential production](free-trade-equilibrium-with-sequential-production.md), take a free trade equilibrium, let $0 = S_0 < S_1 < \dots < S_C = S$ be the stages given by [vertical specialization](vertical-specialization.md), and let $Q_c = Q_c(S_c)$ be the amount of intermediate good $S_c$ that country $c$ produces and exports, with $Q_0$ the total input used at the initial stage.

**Theorem.** For every $c \in \mathcal C$,

$$S_c = S_{c-1} - \frac{1}{\lambda_c} \ln\Bigl(1 - \frac{\lambda_c L_c}{Q_{c-1}}\Bigr), \qquad Q_c = e^{-\lambda_c (S_c - S_{c-1})} Q_{c-1},$$

with boundary conditions $S_0 = 0$ and $S_C = S$.

The first equation equates country $c$'s labor supply with the labor needed to perform stages $S_{c-1}$ to $S_c$ on the $Q_{c-1}$ units imported from country $c - 1$; the second records the units lost at rate $\lambda_c$ along those stages.

## Depends on

- [Free trade equilibrium with sequential production](free-trade-equilibrium-with-sequential-production.md)
- [Vertical specialization in global supply chains](vertical-specialization.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- A. Costinot, J. Vogel and S. Wang, "An elementary theory of global supply chains", *Review of Economic Studies* 80(1):109–144, 2013, <https://doi.org/10.1093/restud/rds023>: Section 3.2, Lemma 1 and equations (5)–(6), derived from conditions (3)–(4). (Read in the published version.)
