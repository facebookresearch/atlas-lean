# No-fast-forwarding theorem for sparse Hamiltonian simulation

Simulating arbitrary $2$-sparse Hamiltonians with $\|H\| \le 1$ for time $t$ to constant accuracy requires $\Omega(t)$ oracle queries (no fast-forwarding), and simulating $2$-sparse Hamiltonians with $\|H\|_{\max} < 1$ for constant time to accuracy $\varepsilon$ requires $\Omega(\log(1/\varepsilon)/\log\log(1/\varepsilon))$ queries.

Let $H$ be a $2$-sparse Hermitian matrix of dimension $N \ge 2$ with $\|H\| \le 1$, accessed via standard sparse-matrix entry and location oracles, and let $t > 0$ and $\varepsilon \in (0, 1/4)$.

**(1) Linear-in-time query lower bound.** (Berry–Ahokas–Cleve–Sanders 2007, Theorem 3) Any quantum algorithm that simulates $e^{-itH}$ to operator-norm (or state-trace-distance) error at most $1/4$ on all $2$-sparse Hamiltonians with $\|H\| \le 1$ must make $\Omega(t)$ oracle queries to $H$.

**(2) Precision query lower bound.** (Berry–Childs–Cleve–Kothari–Somma 2014, Theorem 1.2) For every sufficiently small $\varepsilon \in (0, 1/4)$, there exists a $2$-sparse Hamiltonian $H$ with $\|H\|_{\max} < 1$ such that simulating $e^{-itH}$ for constant time $t = \Theta(1)$ to accuracy $\varepsilon$ requires

$$
\Omega\!\left(\frac{\log(1/\varepsilon)}{\log\log(1/\varepsilon)}\right)
$$

oracle queries. Combined with (1), any general sparse-Hamiltonian simulation algorithm requires $\Omega\bigl(t + \frac{\log(1/\varepsilon)}{\log\log(1/\varepsilon)}\bigr)$ queries, matched in both regimes by QSVT's $O\bigl(\alpha|t| + \frac{\log(1/\varepsilon)}{\log(e + \log(1/\varepsilon)/(\alpha|t|))}\bigr)$ query complexity.

## Proof sketch

Reduce computing the parity of $N$ input bits $x_1, \dots, x_N \in \{0, 1\}$—which requires $\lceil N/2 \rceil$ quantum queries (Beals–Buhrman–Cleve–Mosca–de Wolf 2001 / adversary bound)—to simulating a $2$-sparse $2(N+1) \times 2(N+1)$ hopping Hamiltonian $H_x$ on two parallel chains whose edges cross between the two chains at column $j$ when $x_j = 1$ and stay parallel when $x_j = 0$, with couplings $J_j = \frac{\sqrt{j(N+1-j)}}{N+1}$ (normalized so $\|H_x\| \le 1$). Exact perfect state transfer propagates $|0, 0\rangle$ across the chain in time $t = \frac{\pi(N+1)}{2}$ into $|N, x_1 \oplus \cdots \oplus x_N\rangle$, reading out the parity of $x$ in one measurement; thus any $o(t)$-query simulation would compute $N$-bit parity in $o(N)$ queries, contradiction. The additive $\Omega(\log(1/\varepsilon)/\log\log(1/\varepsilon))$ lower bound follows from a similar reduction to computing the parity of $m = \Theta(\log(1/\varepsilon)/\log\log(1/\varepsilon))$ bits with small coupling angle so the amplitude on the parity bit is $\Theta(\varepsilon)$.

## Depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](hamiltonian-simulation-problem.md)
- [Bounded-error query complexity `Q_ε(f)`](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/query-complexity.md)

## Proof depends on

- [Polynomial method for quantum query complexity](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/polynomial-method-for-quantum-query-complexity.md)

## Sources

- D. W. Berry, G. Ahokas, R. Cleve and B. C. Sanders, *Efficient quantum algorithms for simulating sparse Hamiltonians*, Commun. Math. Phys. 270 (2007), 359–371, Theorem 3. <https://doi.org/10.1007/s00220-006-0150-x>
- D. W. Berry, A. M. Childs, R. Cleve, R. Kothari and R. D. Somma, *Exponential improvement in precision for simulating sparse Hamiltonians*, Proc. 46th Annual ACM STOC (2014), 283–292, Theorem 1.2. <https://doi.org/10.1145/2591796.2591854>
