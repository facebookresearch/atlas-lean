# Fixed points of local contractions

Let $T$ be a local contraction of a $\sigma$-Hausdorff set $F$ with respect to a family of semidistances
$(d_j)_{j \in J}$ and a map $r : J \to J$, with coefficients $\beta_j \in [0, 1)$, and let $A \subseteq F$ be
nonempty, $\sigma$-bounded, sequentially $\sigma$-complete and $T$-invariant. If

$$\beta_j\beta_{r(j)}\cdots\beta_{r^n(j)}\operatorname{diam}_{r^{n+1}(j)}(A) \to 0$$

for every $j$, then $T$ has a fixed point in
$A$, and iterates from any point $h$ with $\beta_j\cdots\beta_{r^n(j)} d_{r^{n+1}(j)}(h, A) \to 0$ converge to it. No
uniform bound $\sup_j \beta_j < 1$ is needed.

## Idea

A Bellman operator with unbounded returns is usually not a contraction for any single metric; the source's motivation
is that on each compact piece of the state space it can contract a semidistance that looks at a slightly larger piece.
Earlier approaches built one metric making the operator a global contraction, which forces the contraction
coefficients to stay uniformly below one. The direct argument here works piece by piece, so the coefficients
$\beta_j$ need no uniform bound below one. The special case $r = \mathrm{id}$ is the corrected form of an earlier
local-contraction theorem whose original proof was faulty.

## Statements

- [Fixed-point theorem for local contractions](fixed-point-theorem-for-local-contractions.md)
- [Fixed point in the closure of an orbit](fixed-point-in-the-closure-of-an-orbit.md)
- [Local contraction with respect to a family of semidistances](local-contraction-with-respect-to-a-family-of-semidistances.md) — the definition
- [Unique fixed point of a 0-local contraction](unique-fixed-point-of-a-zero-local-contraction.md) — the corrected global form

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Sections 2–3 and Appendix A.
