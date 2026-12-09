# Bland's combinatorial linear programming duality for oriented matroids

Every finite oriented-matroid linear program $(M, g, f)$ satisfies combinatorial strong LP duality: if $(M, g, f)$ is both primal feasible and dual feasible, then it admits an optimal complementary circuit–cocircuit pair $(X, Y)$, even when $M$ is non-realizable.

Let $(M, g, f)$ be a finite [oriented-matroid linear program](oriented-matroid-linear-program.md) on $E = \tilde{E} \sqcup \{g, f\}$ ($g \neq f$).

**Weak exclusivity.** A primal feasible solution $X$ and a primal infeasibility certificate $W$ cannot coexist (since $X \perp W$ fails at $g$), and a dual feasible solution $Y$ and a primal unboundedness ray $Z$ cannot coexist (since $Z \perp Y$ fails at $f$).

**Strong combinatorial LP duality.** At least one of the following three conditions holds:

- $(M, g, f)$ admits an optimal complementary pair $(X, Y) \in \mathcal{C}(M) \times \mathcal{C}^*(M)$;
- $(M, g, f)$ admits a primal infeasibility certificate $W \in \mathcal{C}^*(M)$ ($W(f) = 0$, $W(g) = +$, $W|_{\tilde{E}} \ge 0$);
- $(M, g, f)$ admits a primal unboundedness ray $Z \in \mathcal{C}(M)$ ($Z(g) = 0$, $Z(f) = +$, $Z|_{\tilde{E}} \ge 0$).

In particular, $(M, g, f)$ admits an optimal complementary pair $(X, Y)$ if and only if $(M, g, f)$ is both primal feasible and dual feasible.

## Depends on

- [Oriented-matroid linear program](oriented-matroid-linear-program.md)
- [Signed sets, composition, and signed orthogonality](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md)

## Proof depends on

- [Oriented-matroid linear program](oriented-matroid-linear-program.md)
- [Finite pivoting rule for oriented-matroid linear programs](bland-finite-pivoting-rule-oriented-matroids.md)
- [Signed sets, composition, and signed orthogonality](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md)

## Sources

- Robert G. Bland, "A combinatorial abstraction of linear programming", *Journal of Combinatorial Theory, Series B* 23(1) (1977), 33–57, Theorem 3.1, <https://doi.org/10.1016/0095-8956(77)90055-7>.
- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §10.1, Theorem 10.1.12, <https://doi.org/10.1017/CBO9780511586507>.
- Tamás Terlaky, "A finite crisscross method for oriented matroids", *Journal of Combinatorial Theory, Series B* 42(3) (1987), 319–327, <https://doi.org/10.1016/0095-8956(87)90049-9>.
