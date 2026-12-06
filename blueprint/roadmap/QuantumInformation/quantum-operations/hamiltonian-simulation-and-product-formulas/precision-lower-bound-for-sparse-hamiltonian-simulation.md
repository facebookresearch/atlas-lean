# Precision lower bound for sparse Hamiltonian simulation

Simulating $2$-sparse Hamiltonians with $\|H\|_{\max} < 1$ for constant time to accuracy $\varepsilon$ requires $\Omega(\log(1/\varepsilon)/\log\log(1/\varepsilon))$ queries.

Consider $2$-sparse Hermitian matrices accessed via the standard sparse-matrix entry and location oracles.

(Berry–Childs–Cleve–Kothari–Somma 2014, Theorem 1.2) For every sufficiently small $\varepsilon \in (0, 1/4)$, there exists a $2$-sparse Hamiltonian $H$ with $\|H\|_{\max} < 1$ such that simulating $e^{-itH}$ for constant time $t = \Theta(1)$ to accuracy $\varepsilon$ requires

$$
\Omega\!\left(\frac{\log(1/\varepsilon)}{\log\log(1/\varepsilon)}\right)
$$

oracle queries.

## Proof sketch

The lower bound follows from a reduction to computing the parity of $m = \Theta(\log(1/\varepsilon)/\log\log(1/\varepsilon))$ bits with a small coupling angle, so that the amplitude on the parity bit is $\Theta(\varepsilon)$.

## Depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](hamiltonian-simulation-problem.md)

## Proof depends on

- [Query lower bounds from polynomial degree: parity and symmetric functions](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/remaining-clauses-of-degree-consequences-parity-and-symmetri.md)

## Sources

- D. W. Berry, A. M. Childs, R. Cleve, R. Kothari and R. D. Somma, *Exponential improvement in precision for simulating sparse Hamiltonians*, Proc. 46th Annual ACM STOC (2014), 283–292 (full version arXiv:1312.1414v1, Theorem 1.2). <https://doi.org/10.1145/2591796.2591854>
