# Aaronson–Shi theorem: $\Omega(n^{1/3})$ quantum query lower bound for Collision and $\Omega(n^{2/3})$ for Element Distinctness

No quantum algorithm can find a collision in a $2$-to-$1$ black-box function in fewer than $\Omega(n^{1/3})$ queries, and no quantum algorithm can decide Element Distinctness in fewer than $\Omega(n^{2/3})$ queries (matching [Ambainis quantum walk algorithm](../../../QuantumInformation/quantum-operations/quantum-walks-linear-systems-and-adiabatic-evolution/ambainis-quantum-walk-element-distinctness.md)).

**Theorem (Aaronson and Shi, 2004; Kutin, 2005; Ambainis, 2005).** Let $f : [n] \to [m]$ be accessed via a quantum value query oracle.

1. (**Collision lower bound**) When $n$ is even and $m \ge n$, any bounded-error quantum algorithm distinguishing $1$-to-$1$ functions from $2$-to-$1$ functions requires $\Omega\!\left(n^{1/3}\right)$ quantum queries.
2. (**Element Distinctness lower bound**) When $m \ge n$, any bounded-error quantum algorithm deciding Element Distinctness (whether $f$ is injective) requires $\Omega\!\left(n^{2/3}\right)$ quantum queries.

## Depends on

- [Bounded-error value query complexity](value-query-complexity.md)
- [Query algorithm](query-algorithm.md)

## Proof depends on

- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Expansion

Follow the polynomial method ([the polynomial method](polynomial-method-for-quantum-query-complexity.md)) combined with Aaronson–Shi symmetrization, Kutin's small-range collision refinement, and Ambainis's small-range Element Distinctness proof: (1) any $T$-query quantum algorithm's acceptance probability is a multilinear polynomial of degree at most $2T$ in the indicator variables $\delta_{i, j} = \mathbf{1}_{f(i) = j}$; (2) symmetrizing over all permutations of the domain $[n]$ and range $[m]$ yields a bivariate polynomial $q(r, s)$ of degree at most $2T$ whose values at integer pairs $(r, s)$ encode the acceptance probability on $r$-to-$1$ functions restricted to $s$ range values; (3) apply Markov–Bernstein / Paturi approximation-theory bounds on univariate restrictions of $q$ to prove $\deg(q) = \Omega(n^{1/3})$, giving $T = \Omega(n^{1/3})$; and (4) reduce Collision on blocks (Ambainis, 2005 for $m \ge n$) to obtain the $\Omega(n^{2/3})$ lower bound for Element Distinctness.

## Background

- [Ambainis's theorem: $O(n^{2/3})$ quantum walk algorithm for Element Distinctness](../../../QuantumInformation/quantum-operations/quantum-walks-linear-systems-and-adiabatic-evolution/ambainis-quantum-walk-element-distinctness.md)

## Sources

- S. Aaronson and Y. Shi, "Quantum lower bounds for the collision and the element distinctness problems", *Journal of the ACM* 51(4) (2004), 595–605 (conference version: *STOC 2002*, 635–642).
- S. Kutin, "Quantum lower bound for the collision problem with small range", *Theory of Computing* 1 (2005), 29–36.
- A. Ambainis, "Polynomial degree and lower bounds in quantum complexity: collision and element distinctness with small range", *Theory of Computing* 1 (2005), 37–46.
