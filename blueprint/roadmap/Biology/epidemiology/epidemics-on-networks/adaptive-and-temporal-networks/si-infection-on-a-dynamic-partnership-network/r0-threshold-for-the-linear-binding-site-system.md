# R0 threshold for the linear binding-site system

This page asks whether the basic reproduction number of an SI infection on a dynamic partnership network, computed from binding sites, decides whether the linearized early-epidemic binding-site system grows or decays.

On the binding-site partnership network of [Binding-site partnership network and its stationary degree distribution](binding-site-partnership-network-and-its-stationary-degree-distribution.md), every individual has $n$ binding sites: its partnership capacity $n$ is the maximum number of partners it can have at the same time. Superimpose an SI infection transmitted within each susceptible–infected partnership at rate $\beta > 0$; infected individuals stay infectious until death. Track binding sites of infected individuals in the linearized (early-epidemic) system by state: $A$ (free), $B_k$ (occupied by a susceptible partner who has $k$ partners, $k = 1, \dots, n$), and $C$ (occupied by an infectious partner). Under the **mean field at distance one** closure, a susceptible partner of a newly infected individual is assumed to have $k$ partners with probability $Q_k$, the probability that an individual chosen by first sampling a partnership and then one of its two partners at random has $k$ partners. The linearized binding-site dynamics are $\dot X = (T + \Sigma)X$ on $X = (X_A, X_{B_1}, \dots, X_{B_n}, X_C)$, the fractions of the binding-site population in the states $A, B_1, \dots, B_n, C$, where $\Sigma$ collects transitions and deaths (a matrix with non-negative off-diagonal entries and invertible, with $-\Sigma^{-1} \ge 0$) and $T \ge 0$ collects transmissions. Every column of $T$ is $\beta\,\phi_j$ or $0$, with

$$\phi_j = (n-j)\,\psi_A + (j-1)\,\psi_B + \psi_C, \qquad \psi_A = e_A,\ \psi_B = (0, Q_1, \dots, Q_n, 0)^{\top},\ \psi_C = e_C,$$

describing the $n$ sites of an individual just infected while having $j$ partners. Here $e_A$ and $e_C$ are the unit vectors of the states $A$ and $C$.

The dominant eigenvalue of a matrix is its eigenvalue with the largest real part. The basic reproduction number $R_0$ of this splitting, in the sense of [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md), is the dominant eigenvalue of the next-generation matrix $T(-\Sigma)^{-1}$.

**Theorem.** $R_0$, defined as the dominant eigenvalue of the next-generation matrix $T(-\Sigma)^{-1}$, is a threshold parameter for the zero state of $\dot X = (T+\Sigma)X$: $\operatorname{sgn}(R_0 - 1) = \operatorname{sgn}(r)$, where $r$ is the dominant eigenvalue of $T + \Sigma$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Binding-site partnership network and its stationary degree distribution](binding-site-partnership-network-and-its-stationary-degree-distribution.md)

## Proof depends on

- [Next-generation threshold for stability of the disease-free equilibrium](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Next-generation threshold for instability of the disease-free equilibrium](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-iff-one-lt-r0.md)

## Expansion

This is the standard next-generation threshold for a positive-off-diagonal splitting $T + \Sigma$ with $\Sigma$ stable, proved via Perron–Frobenius theory. The closure makes the model approximate: for $n = 2$, partner states are not independent, so the binding-site description is a moment closure rather than an exact reduction of the network process. When $n = 1$ the model reduces to a pair-formation model.

## Sources

- K. Y. Leung, M. Kretzschmar, O. Diekmann, "SI infection on a dynamic partnership network: characterization of $R_0$", Journal of Mathematical Biology 71(1) (2015) 1–56, Section 5.3, Theorem 1, <https://doi.org/10.1007/s00285-014-0808-5>, PMCID PMC4430681.
