# Banerjee inequality for bounded real loop dependence

Banerjee's inequality computes the exact minimum and maximum of an affine subscript difference over a rectangular iteration box by separating positive and negative coefficients, proving loop independence whenever the constant term falls outside that interval.

For any real number $a \in \mathbb{R}$, define its positive and negative parts $a^+ = \max(a, 0) \ge 0$ and $a^- = \max(-a, 0) \ge 0$, so that $a = a^+ - a^-$. Consider a linear dependence equation $\sum_{k=1}^m a_k x_k = c$ with real coefficients $a_k, c \in \mathbb{R}$ over a nonempty rectangular box $\mathcal{B} = \prod_{k=1}^m [L_k, U_k] \subset \mathbb{R}^m$ with finite bounds $L_k \le U_k$.

Define the extremal Banerjee bounds:

$$
B_{\min} = \sum_{k=1}^m \bigl(a_k^+ L_k - a_k^- U_k\bigr), \qquad B_{\max} = \sum_{k=1}^m \bigl(a_k^+ U_k - a_k^- L_k\bigr).
$$

**Theorem (Banerjee's Inequality).**

**1. Extremal attainment.** For every $x \in \mathcal{B}$, $B_{\min} \le \sum_{k=1}^m a_k x_k \le B_{\max}$, and both bounds are attained at vertices of $\mathcal{B}$.

**2. Real-feasibility characterization.** Because $\mathcal{B}$ is connected and the linear form is continuous, there exists a *real* solution $x \in \mathcal{B}$ to $\sum_{k=1}^m a_k x_k = c$ if and only if

$$
B_{\min} \le c \le B_{\max}.
$$

**3. Independence certificate.** Consequently, if $c < B_{\min}$ or $c > B_{\max}$, then no integer solution exists inside $\mathcal{B} \cap \mathbb{Z}^m$, proving that the corresponding [dependence polyhedron](array-data-dependence-and-distance-vectors.md) is empty.

## Proof sketch

For each coordinate $k$ with $L_k \le x_k \le U_k$, since $a_k^+ \ge 0$ and $a_k^- \ge 0$ we have $a_k^+ L_k \le a_k^+ x_k \le a_k^+ U_k$ and $-a_k^- U_k \le -a_k^- x_k \le -a_k^- L_k$. Adding gives $a_k^+ L_k - a_k^- U_k \le a_k x_k \le a_k^+ U_k - a_k^- L_k$, with equality on the lower bound when $x_k = L_k$ (if $a_k \ge 0$) or $x_k = U_k$ (if $a_k < 0$), and symmetrically for the upper bound. Summing over $k = 1, \dots, m$ establishes (1); the intermediate value theorem on the convex (hence connected) box $\mathcal{B}$ establishes (2); and $\mathcal{B} \cap \mathbb{Z}^m \subseteq \mathcal{B}$ establishes (3).

## Depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)

## Proof depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)

## Sources

- U. Banerjee, *Dependence Analysis for Supercomputing*, Kluwer Academic Publishers, 1988, [doi:10.1007/978-1-4684-6894-6](https://doi.org/10.1007/978-1-4684-6894-6), Chapter 4 (Bounds of Linear Functions) and Chapter 6 (Dependence Tests).
- R. Allen and K. Kennedy, *Optimizing Compilers for Modern Architectures*, Morgan Kaufmann, 2001, Section 3.3.3 (The Banerjee Inequality).
