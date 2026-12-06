# Log-rank lower bound for equality

Applying the log-rank lower bound to the identity communication matrix $M_{\mathrm{EQ}_n} = I_{2^n}$ yields $D(\mathrm{EQ}_n) \ge n$ for every integer $n \ge 0$ (one bit below the exact value $D(\mathrm{EQ}_n) = n + 1$ for $n \ge 1$).

## Statement

For every integer $n \ge 0$ and every field $K$, the deterministic two-party communication complexity of $\mathrm{EQ}_n : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$ satisfies

$$
D(\mathrm{EQ}_n) \ge \lceil \log_2 \operatorname{rank}_K(M_{\mathrm{EQ}_n}) \rceil = \lceil \log_2(2^n) \rceil = n.
$$

## Proof

Fix any field $K$ (for example $K = \mathbb{Q}$ or $K = \mathbb{F}_2$). Each leaf $\ell$ of a deterministic protocol tree of depth $d$ determines a monochromatic rectangle $R_\ell = A_\ell \times B_\ell$. Every $1$-leaf contributes a rank-$1$ matrix over $K$, and because the $1$-leaves partition the $1$-entries of $M_{\mathrm{EQ}_n}$, subadditivity of rank yields $\operatorname{rank}_K(M_{\mathrm{EQ}_n}) \le 2^d$. Combining the log-rank lower bound with $\operatorname{rank}_K(M_{\mathrm{EQ}_n}) = 2^n$ gives

$$
D(\mathrm{EQ}_n) \ge \lceil \log_2(2^n) \rceil = n.
$$

For $n = 0$, both sides equal $0$. For $n \ge 1$, the bound $n$ is one bit short of the exact value $D(\mathrm{EQ}_n) = n + 1$, which additionally uses the existence of at least one $0$-leaf.

## Depends on

- [Equality function](../deterministic-communication-protocols/eq-fn.md)
- [Communication matrix](../deterministic-communication-protocols/comm-matrix.md)

## Proof depends on

- [Communication matrix of equality is the identity matrix](equality-matrix-is-identity.md)
- [Log-rank lower bound](../deterministic-communication-protocols/log-rank-le-comm-complexity.md)

## Background

- [Deterministic communication complexity of equality](../deterministic-communication-protocols/comm-complexity-eq-fn.md): Exact deterministic communication complexity $D(\mathrm{EQ}_n) = n + 1$ for $n \ge 1$.

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 1.4, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948).
- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University Press, 2020, Chapter 2, Theorem 2.11, [https://doi.org/10.1017/9781108671644](https://doi.org/10.1017/9781108671644).
