# Cryptomorphic equivalence of signed circuits and chirotopes

On a finite ground set $E$, rank-$r$ oriented matroids defined by signed circuits stand in canonical bijection with rank-$r$ chirotopes up to global negation, characterized over a fixed matroid basis family by the 3-term Grassmann–Plücker relations.

Let $E$ be a finite set and $0 \le r \le |E|$. There is a canonical bijection between signed-circuit families $\mathcal{C} \subseteq \{+, -, 0\}^E$ of rank-$r$ finite oriented matroids (satisfying (C0)–(C3)) and opposite pairs $\{\chi, -\chi\}$ of rank-$r$ [chirotopes](chirotope-and-grassmann-plucker-axioms.md) on $E$ (satisfying (B0)–(B2)), preserving the underlying matroid $\underline{M}$. Under this bijection:

- For $r \ge 1$, every signed circuit $X \in \mathcal{C}$ of support $C = \underline{X}$, every pair of distinct elements $e, f \in C$, and every ordered $(r - 1)$-tuple $(x_2, \dots, x_r) \in E^{r-1}$ such that $\{e, x_2, \dots, x_r\}$ is a basis of $\underline{M}$ containing $C \setminus \{e, f\}$ (so that $\{f, x_2, \dots, x_r\}$ is also a basis) satisfy

    $$
    X(e)\,X(f) = -\chi(e, x_2, \dots, x_r)\,\chi(f, x_2, \dots, x_r).
    $$

- For $r = 0$, every element of $E$ is a loop, $\mathcal{C} = \{\pm(\{e\}, \emptyset) : e \in E\}$, and $\chi(\emptyset) = \pm 1$.
- Equivalently, given that the nonzero $r$-subsets of an alternating map $\chi \colon E^r \to \{-1, 0, +1\}$ form the basis family of a rank-$r$ matroid on $E$, $\chi$ satisfies the full Grassmann–Plücker axiom (B2) (vacuous at $r = 0$, automatic at $r = 1$) if and only if $\chi$ satisfies all 3-term Grassmann–Plücker relations (for $r \ge 2$).

## Depends on

- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Chirotope and Grassmann–Plücker axioms](chirotope-and-grassmann-plucker-axioms.md)

## Proof depends on

- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Equivalence of weak and strong signed-circuit elimination](strong-and-weak-signed-circuit-elimination.md)
- [Chirotope and Grassmann–Plücker axioms](chirotope-and-grassmann-plucker-axioms.md)

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§3.5–3.6, Theorem 3.5.5, Corollary 3.5.12, and Theorem 3.6.2, <https://doi.org/10.1017/CBO9780511586507>.
- Andreas Dress and Walter Wenzel, "Grassmann–Plücker relations and matroids with coefficients", *Advances in Mathematics* 86(1) (1991), 68–110, Theorem 2.4, <https://doi.org/10.1016/0001-8708(91)90036-7>.
- Jim Lawrence, "Oriented matroids and multiply ordered sets", *Linear Algebra and its Applications* 48 (1982), 1–12, <https://doi.org/10.1016/0024-3795(82)90094-5>.
