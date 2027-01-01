# Brent: parallel evaluation of general arithmetic expressions

Brent proved that every arithmetic expression with $n$ atoms built from $+$, $-$, $\times$ and $\div$, each atom used once, can be evaluated with $p$ processors in at most $4\log_2 n + 10(n-1)/p$ unit steps, computing a division-free numerator and denominator and dividing once at the end (a single atom needs no operation).

**Theorem (Brent, 1974).** An *arithmetic expression* with $n \ge 1$ atoms is a rooted binary tree whose $n$ leaves are labelled by distinct indeterminates $x_1, \dots, x_n$ (each atom occurs exactly once, and subexpressions are not shared) and whose internal nodes are labelled by $+$, $-$, $\times$ or $\div$; it denotes a rational function $E \in K(x_1, \dots, x_n)$ over a field $K$, provided no divisor in it is the zero rational function. (a) (§3, Theorem 1.) There are polynomials $F, G \in K[x_1, \dots, x_n]$, computed together by a division-free straight-line computation from the atoms in which intermediate results may be shared, with $G$ not the zero polynomial, such that $E = F/G$ as rational functions, that is $E \cdot G = F$ in $K(x_1, \dots, x_n)$. (b) (§4, Corollary 1.) In the model where each of $p \ge 1$ processors performs one arithmetic operation ($+$, $-$, $\times$ or $\div$ on elements of $K$) per unit step and communication is free, $E$ can be evaluated at a point in at most

$$
4 \log_2 n + \frac{10\,(n - 1)}{p}
$$

steps. For $n=1$ return the lone atom without division. Otherwise compute $F$ and $G$ and perform one final division $F/G$ where defined. Evaluation of $F/G$ at a point $a \in K^n$ with $G(a) \ne 0$ returns the value at $a$ of the rational function $E$; in particular it agrees with the step-by-step evaluation of the original expression whenever all divisions of the original expression are defined at $a$ and $G(a) \ne 0$. The statement is about the rational function $E$; it does not assert that $G(a) \ne 0$ at every point where the original expression is defined.

## Expansion

Brent's restructuring rests on the observation that, because each atom occurs once, an expression depends on any one of its subexpressions $X$ in a fractional linear way: $E = (\alpha X + \beta)/(\gamma X + \delta)$, where $\alpha, \beta, \gamma, \delta$ are rational functions of the atoms outside $X$, obtained from the expression with $X$ replaced by a new indeterminate. The proof of Theorem 1 chooses a subexpression $X$ containing a suitable fraction of the atoms, recursively computes numerator and denominator of $X$ and of the coefficients, and combines them without division, so that numerators and denominators are carried separately and intermediate results are shared between $F$, $G$ and the coefficient computations. A recurrence for the depth of this computation gives the term $4 \log_2 n$, while the total number of operations is at most of order $n$. Corollary 1 then schedules these operations on $p$ processors by Brent's scheduling principle: a computation with $W$ operations and depth $D$ runs in at most $D + W/p$ steps, which produces the term $10(n-1)/p$. The single final division is the only division performed.

Key points to keep separate: the identity $E = F/G$ holds in the field of rational functions (equivalently, after cross multiplication), while evaluation at a point additionally needs the relevant denominators to be nonzero there.

Key unstated prerequisites needed before this node is ready for formalization:

- Arithmetic expressions as rooted binary trees with distinct atoms, and the rational function they denote.
- The fractional linear dependence $E = (\alpha X + \beta)/(\gamma X + \delta)$ of a read-once expression on a subexpression $X$.
- Existence of a subexpression containing a suitable fraction of the atoms of a binary tree, and the depth and operation-count recurrences of Brent's Theorem 1.
- Brent's scheduling principle: a computation of $W$ operations and depth $D$ runs on $p$ processors in at most $D + W/p$ steps.

## Depends on

None.

## Proof depends on

- [Brent's theorem with the work and span laws](../work-span-model-and-brent-s-theorem/brent.md)

## Sources

- R. P. Brent, “The Parallel Evaluation of General Arithmetic Expressions”, *Journal of the ACM* 21(2) (1974), 201–206, [doi:10.1145/321812.321815](https://doi.org/10.1145/321812.321815) (§3, Theorem 1: the division-free computation of $F$ and $G$; §4, Corollary 1: the bound $4\log_2 n + 10(n-1)/p$).
