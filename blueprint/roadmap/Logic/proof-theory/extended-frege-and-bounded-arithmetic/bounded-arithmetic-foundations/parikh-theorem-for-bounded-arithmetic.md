# Parikh's theorem for bounded arithmetic

Whenever a bounded arithmetic theory such as $I\Delta_0$ or $S_2$ proves $\forall \bar{x}\, \exists y\, \varphi(\bar{x}, y)$ for a bounded formula $\varphi$, there exists a term $t(\bar{x})$ of the language such that the theory already proves $\forall \bar{x}\, \exists y \le t(\bar{x})\, \varphi(\bar{x}, y)$.

Let $T$ be a first-order theory of bounded arithmetic whose nonlogical axioms are bounded formulas (with an order relation $\le$ such that every term is bounded by a monotone term), specifically $I\Delta_0$ in $\{0, S, +, \cdot, \le\}$ or any of $S^i_2, T^i_2, S_2$ ($i \ge 0$) in Buss's language $L_2$.

**Theorem (Parikh).** Let $\varphi(\bar{x}, y)$ be a bounded formula in the language of $T$ with no free variables other than $\bar{x}, y$. If

$$
T \vdash \forall \bar{x}\, \exists y\, \varphi(\bar{x}, y),
$$

then there exists a term $t(\bar{x})$ in the language of $T$ such that

$$
T \vdash \forall \bar{x}\, \exists y \le t(\bar{x})\, \varphi(\bar{x}, y).
$$

In particular, in $I\Delta_0$ every provably total $\Delta_0$-definable function has polynomial growth in its numerical inputs (so exponentiation $2^x$ is not provably total in $I\Delta_0$), and in $S_2$ every provably total boundedly definable function has output binary length bounded by a polynomial in the input binary lengths.

**Proof sketch.** Formulate $T$ in a sequent calculus (or use a compactness/cut-elimination argument): by free-cut elimination, any proof of $\longrightarrow \exists y\, \varphi(\bar{x}, y)$ contains only bounded formulas and subformulas of $\exists y\, \varphi(\bar{x}, y)$. A structural induction on the free-cut-free derivation replaces each unbounded existential occurrence of $\exists y\, \varphi$ by $\exists y \le t$ for a term $t$ built from the witnessing terms appearing in the derivation's $\exists$-right rules and the bounding terms of induction inferences.

## Depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Proof depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Sources

- R. Parikh, "Existence and feasibility in arithmetic", *Journal of Symbolic Logic* 36(3):494–508, 1971, [doi:10.2307/2269958](https://doi.org/10.2307/2269958) (Theorem 2: bounding provably total bounded formulas by terms).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 5.1, Theorem 5.1.1).
- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter III, Section III.2: Parikh's theorem, and Chapter V, Section V.3: two-sorted Parikh theorem).
