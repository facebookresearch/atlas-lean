# Fixed points of local contractions

Let $T$ be a local contraction of a $\sigma$-Hausdorff set $F$ with respect to a family of semidistances
$(d_j)_{j \in J}$ and a map $r : J \to J$, with coefficients $\beta_j \in [0, 1)$, and let $A \subseteq F$ be
nonempty, $\sigma$-bounded, sequentially $\sigma$-complete and $T$-invariant. If

$$\beta_j\beta_{r(j)}\cdots\beta_{r^n(j)}\operatorname{diam}_{r^{n+1}(j)}(A) \to 0$$

for every $j$, then $T$ has a fixed point in
$A$, and iterates from any point $h$ with $\beta_j\cdots\beta_{r^n(j)} d_{r^{n+1}(j)}(h, A) \to 0$ converge to it. No
uniform bound $\sup_j \beta_j < 1$ is needed.

## Idea

Earlier fixed-point results for local contractions construct a metric that makes the local contraction a global contraction on a specific subspace, at the cost of contraction coefficients uniformly bounded away from one. The source proves its theorem by direct arguments that do not apply the Banach contraction theorem for a specific metric, so the coefficients $\beta_j$ may have supremum one and the family of semidistances need not be countable. Its case $r = \mathrm{id}$ (Corollary 2.1) generalizes a result first stated by Rincón-Zapatero and Rodríguez-Palmero (2003), whose proof the source reports as not correct.

## Statements

- [Fixed-point theorem for local contractions](fixed-point-theorem-for-local-contractions.md)
- [Fixed point in the closure of an orbit](fixed-point-in-the-closure-of-an-orbit.md)
- [Local contraction with respect to a family of semidistances](local-contraction-with-respect-to-a-family-of-semidistances.md) — the definition
- [Unique fixed point of a 0-local contraction](unique-fixed-point-of-a-zero-local-contraction.md) — the case $r = \mathrm{id}$

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Sections 2–3 and Appendix A.
