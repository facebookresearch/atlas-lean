# Gaudry–Thériault index calculus on fixed-genus hyperelliptic curves

For a fixed genus $g \ge 3$ and $q \to \infty$, Gaudry's index calculus and its double-large-prime refinement (Thériault; Gaudry–Thomé–Thériault–Diem) solve the HECDLP in $\mathrm{Jac}(C)(\mathbb{F}_q)$ in heuristic expected time $\tilde{O}(q^{2 - 2/g})$, strictly beating generic $O(q^{g/2})$ algorithms for all $g \ge 3$.

Let $g \ge 3$ be a fixed integer and let $C/\mathbb{F}_q$ be an imaginary hyperelliptic curve of genus $g$ over $\mathbb{F}_q$ whose Jacobian contains a cyclic subgroup $\langle D_1 \rangle$ of large prime order $n \approx q^g$.

Define a **factor base** $\mathcal{F}$ consisting of prime degree-$1$ reduced divisors (points $(x, y) \in C(\mathbb{F}_q)$ up to hyperelliptic involution) of size $B = |\mathcal{F}| \approx q^{1 - 1/g}$ (for double-large-prime index calculus, or $B = q$ for basic Gaudry index calculus).

1. **Basic index calculus (Gaudry):** Taking all $O(q)$ rational points as the factor base, a random reduced divisor $(u, v)$ splits completely over $\mathcal{F}$ with probability $\approx 1/g!$. Collecting $O(q)$ relations and solving the resulting sparse linear system of weight $g$ modulo $n$ by Wiedemann/Lanczos solves HECDLP in expected time $\tilde{O}(q^2)$ (for fixed $g$), beating Pollard rho $O(q^{g/2})$ for $g \ge 5$.
2. **Double-large-prime index calculus (Gaudry–Thomé–Thériault–Diem):** Restricting the factor base to size $B = \Theta(q^{1 - 1/g})$ and combining partial relations carrying up to two large primes outside $\mathcal{F}$ via graph-cycle merging yields a sparse linear system of dimension $O(q^{1 - 1/g})$, solving HECDLP in heuristic expected time

$$
\tilde{O}\!\left(q^{2 - 2/g}\right) \qquad (g \ge 3,\; q \to \infty),
$$

which equals $\tilde{O}(q^{4/3})$ at genus $g = 3$ (beating generic $O(q^{3/2})$) and $\tilde{O}(q^{3/2})$ at genus $g = 4$ (beating generic $O(q^2)$).

## Depends on

- [Hyperelliptic curve discrete logarithm problem (HECDLP)](hyperelliptic-curve-discrete-logarithm-problem.md)

## Proof depends on

- [Hyperelliptic curve discrete logarithm problem (HECDLP)](hyperelliptic-curve-discrete-logarithm-problem.md)

## Expansion

Break down into: (1) smoothness probability of degree-$g$ polynomials over $\mathbb{F}_q$ into distinct linear factors ($\approx 1/g!$); (2) large-prime graph component / giant-component threshold for $B = \Theta(q^{1 - 1/g})$; (3) sparse linear algebra cost $O(g B^2) = \tilde{O}(q^{2 - 2/g})$ via block Wiedemann.

## Sources

- P. Gaudry, "An algorithm for solving the discrete log problem on hyperelliptic curves", in *EUROCRYPT 2000*, Lecture Notes in Computer Science 1807, Springer, 2000, pp. 19–34, [doi:10.1007/3-540-45539-6_2](https://doi.org/10.1007/3-540-45539-6_2).
- P. Gaudry, E. Thomé, N. Thériault, and C. Diem, "A double large prime variation for small genus hyperelliptic index calculus", *Mathematics of Computation* **76** (2007), 475–492, [doi:10.1090/S0025-5718-06-01900-4](https://doi.org/10.1090/S0025-5718-06-01900-4), Theorem 1.
