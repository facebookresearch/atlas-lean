# P-recursive sequence over a field of characteristic zero

A sequence $(a_n)_{n \ge 0}$ in a field $K$ of characteristic $0$ is P-recursive (polynomially recursive, or holonomic) when it satisfies a nontrivial homogeneous linear recurrence with polynomial coefficients in $n$.

Let $K$ be a field of characteristic $0$. A sequence $a = (a_n)_{n \ge 0}$ with entries in $K$ is **P-recursive** (or **polynomially recursive**) of order at most $d \in \mathbb{N}$ if there exist polynomials $P_0, P_1, \dots, P_d \in K[n]$, not all identically zero, such that

$$
P_d(n)\, a_{n + d} + P_{d - 1}(n)\, a_{n + d - 1} + \cdots + P_0(n)\, a_n = 0
$$

for every natural number $n \in \mathbb{N}$. After discarding vanishing leading coefficients (lowering $d$ until $P_d \neq 0$), the integer $d$ is the **order** of the recurrence. Every C-finite sequence (constant coefficients $P_i \in K$) is P-recursive, and any sequence obtained by modifying finitely many initial terms of a P-recursive sequence remains P-recursive (multiplying the recurrence by $\prod_{k=0}^{N - 1} (n - k)$ annihilates the prefix discrepancy).

## Remarks

This extends the integer-valued notion on [P-recursive sequences](../../../NumberTheory/linear-recurrences/recurrence-theory/is-precursive-sequence.md) and the constant-coefficient case on [C-finite polynomial sequences](../sequence-transforms/is-cfinite-sequence.md) to sequences over an arbitrary field of characteristic $0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. P. Stanley, "Differentiably finite power series," *European J. Combin.* 1 (1980), 175–188 (§3), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), Chapter 6 (§6.4, Definition 6.4.1), <https://doi.org/10.1017/CBO9780511609589>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.1), <https://doi.org/10.1007/978-3-7091-0445-3>.
