# Aaronson–Shi theorem: Ω(n^{1/3}) quantum query lower bound for Collision and Ω(n^{2/3}) for Element Distinctness

No quantum algorithm can find a collision in a $2$-to-$1$ black-box function in fewer than $\Omega(n^{1/3})$ queries, and no quantum algorithm can decide Element Distinctness in fewer than $\Omega(n^{2/3})$ queries (matching Ambainis's quantum walk).

**Theorem (Aaronson and Shi, 2004; Kutin, 2005; Ambainis, 2005).** Let $f : [n] \to [m]$ be accessed via a quantum query oracle.

1. (**Collision lower bound**) When $n$ is even and $m \ge n$, any bounded-error quantum algorithm distinguishing $1$-to-$1$ functions from $2$-to-$1$ functions requires $\Omega\!\left(n^{1/3}\right)$ quantum queries.
2. (**Element Distinctness lower bound**) When $m \ge n$, any bounded-error quantum algorithm deciding Element Distinctness (whether $f$ is injective) requires $\Omega\!\left(n^{2/3}\right)$ quantum queries.

## Depends on

- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Proof depends on

- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Expansion

Follow the polynomial method of Beals–Buhrman–Cleve–Mosca–de Wolf combined with Aaronson–Shi symmetrization (and Kutin's refinement removing the $m \ge 3n/2$ range restriction): (1) any $T$-query quantum algorithm's acceptance probability is a multilinear polynomial of degree at most $2T$ in the indicator variables $\delta_{i, j} = \mathbf{1}_{f(i) = j}$; (2) symmetrizing over all permutations of the domain $[n]$ and range $[m]$ yields a bivariate polynomial $q(r, s)$ of degree at most $2T$ whose values at integer pairs $(r, s)$ encode the acceptance probability on $r$-to-$1$ functions restricted to $s$ range values; (3) apply Markov–Bernstein / Paturi approximation-theory bounds on univariate restrictions of $q$ to prove $\deg(q) = \Omega(n^{1/3})$, giving $T = \Omega(n^{1/3})$; and (4) reduce Collision on $n^{1/2}$ blocks (or use the Ambainis/Shi direct reduction) to obtain the $\Omega(n^{2/3})$ lower bound for Element Distinctness.

## Sources

- S. Aaronson and Y. Shi, "Quantum lower bounds for the collision and the element distinctness problems", *Journal of the ACM* 51(4) (2004), 595–605 (conference version: *STOC 2002*, 635–642).
- S. Kutin, "Quantum lower bound for the collision problem with small range", *Theory of Computing* 1 (2005), 29–36.
- A. Ambainis, "Polynomial degree and lower bounds in quantum complexity: collision and element distinctness with small range", *Theory of Computing* 1 (2005), 37–46.
