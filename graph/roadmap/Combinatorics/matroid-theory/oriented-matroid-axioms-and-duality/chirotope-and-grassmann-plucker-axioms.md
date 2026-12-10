# Chirotope and Grassmann–Plücker axioms

A rank-$r$ chirotope on a finite set $E$ is a nonzero alternating sign function $\chi \colon E^r \to \{-1, 0, +1\}$ (considered up to global negation) that satisfies the Grassmann–Plücker sign relations for $r \ge 1$, abstracting the signs of maximal minors of a real matrix.

Let $E$ be a finite set and let $r$ be an integer with $0 \le r \le |E|$. A map $\chi \colon E^r \to \{-1, 0, +1\}$ is a **chirotope** of rank $r$ on $E$ if it satisfies:

- **(B0) Non-triviality:** $\chi$ is not identically zero. For $r = 0$, the unique empty tuple maps to $+1$ or $-1$.
- **(B1) Alternating property:** $\chi$ changes sign by $\operatorname{sgn}(\pi)$ under every permutation $\pi \in S_r$ of its $r$ arguments, and $\chi(x_1, \dots, x_r) = 0$ whenever two arguments coincide.
- **(B2) Grassmann–Plücker sign relation (for $r \ge 1$; vacuous for $r = 0$):** for all $x_1, \dots, x_r, y_1, \dots, y_r \in E$, the $r + 1$ exchange products below are either all zero or contain both $+1$ and $-1$.

Explicitly, (B1) states that for every $\pi \in S_r$ and all $x_1, \dots, x_r \in E$,

$$
\chi(x_{\pi(1)}, \dots, x_{\pi(r)}) = \operatorname{sgn}(\pi)\,\chi(x_1, \dots, x_r),
$$

and for $r \ge 1$, axiom (B2) requires that the multiset of $r + 1$ signs

$$
\left\{-\chi(x_1, \dots, x_r)\,\chi(y_1, \dots, y_r)\right\} \cup \left\{\chi(x_1, \dots, x_{i-1}, y_1, x_{i+1}, \dots, x_r)\,\chi(x_i, y_2, \dots, y_r) : 1 \le i \le r\right\}
$$

either is contained in $\{0\}$ or contains both $+1$ and $-1$. Two chirotopes $\chi$ and $-\chi$ are identified as an **oriented matroid chirotope** $\{\chi, -\chi\}$. The set of unordered $r$-subsets $\{x_1, \dots, x_r\} \subseteq E$ on which $\chi(x_1, \dots, x_r) \neq 0$ automatically satisfies symmetric basis exchange and therefore forms the basis family of a rank-$r$ [matroid](../representability-of-matroids/matroids-given-by-rank-functions.md) $\underline{M}$ on $E$.

For $r \ge 2$, specializing (B2) to tuples sharing $r - 2$ common entries $z = (z_1, \dots, z_{r-2}) \in E^{r-2}$ and four elements $a, b, c, d \in E$ yields the **3-term Grassmann–Plücker relation**: the three products

$$
\chi(z, a, b)\,\chi(z, c, d), \qquad -\chi(z, a, c)\,\chi(z, b, d), \qquad \chi(z, a, d)\,\chi(z, b, c)
$$

are either all zero or contain both $+1$ and $-1$. For $r = 0$, axiom (B2) is vacuous; for $r = 1$, (B2) gives $\{-\chi(x_1)\chi(y_1),\, \chi(y_1)\chi(x_1)\}$, which automatically holds for every nonzero map $\chi \colon E \to \{-1, 0, +1\}$.

## Depends on

- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §3.5, Definition 3.5.3 and Theorem 3.5.5, <https://doi.org/10.1017/CBO9780511586507>.
- Andreas Dress and Walter Wenzel, "Grassmann–Plücker relations and matroids with coefficients", *Advances in Mathematics* 86(1) (1991), 68–110, §2, <https://doi.org/10.1016/0001-8708(91)90036-7>.
- Jim Lawrence, "Oriented matroids and multiply ordered sets", *Linear Algebra and its Applications* 48 (1982), 1–12, <https://doi.org/10.1016/0024-3795(82)90094-5>.
