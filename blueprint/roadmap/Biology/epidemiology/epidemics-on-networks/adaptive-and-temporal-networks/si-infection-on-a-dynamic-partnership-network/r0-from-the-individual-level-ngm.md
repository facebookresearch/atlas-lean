# R0 from the individual-level NGM

This page concerns the meaning of the basic reproduction number of an SI infection on a dynamic partnership network in terms of individuals rather than binding sites. It uses a next-generation matrix on individuals indexed by their number of partners at infection.

On the binding-site partnership network of [Binding-site partnership network and its stationary degree distribution](binding-site-partnership-network-and-its-stationary-degree-distribution.md), every individual has $n$ binding sites: its partnership capacity $n$ is the maximum number of partners it can have at the same time. Superimpose an SI infection transmitted within each susceptible–infected partnership at rate $\beta > 0$; infected individuals stay infectious until death. Track binding sites of infected individuals in the linearized (early-epidemic) system by state: $A$ (free), $B_k$ (occupied by a susceptible partner who has $k$ partners, $k = 1, \dots, n$), and $C$ (occupied by an infectious partner). Under the **mean field at distance one** closure, a susceptible partner of a newly infected individual is assumed to have $k$ partners with probability $Q_k$, the probability that an individual chosen by first sampling a partnership and then one of its two partners at random has $k$ partners. The linearized binding-site dynamics are $\dot X = (T + \Sigma)X$ on $X = (X_A, X_{B_1}, \dots, X_{B_n}, X_C)$, the fractions of the binding-site population in the states $A, B_1, \dots, B_n, C$, where $\Sigma$ collects transitions and deaths (a matrix with non-negative off-diagonal entries and invertible, with $-\Sigma^{-1} \ge 0$) and $T \ge 0$ collects transmissions. Every column of $T$ is $\beta\,\phi_j$ or $0$, with

$$\phi_j = (n-j)\,\psi_A + (j-1)\,\psi_B + \psi_C, \qquad \psi_A = e_A,\ \psi_B = (0, Q_1, \dots, Q_n, 0)^{\top},\ \psi_C = e_C,$$

describing the $n$ sites of an individual just infected while having $j$ partners. Here $e_A$ and $e_C$ are the unit vectors of the states $A$ and $C$. So $\phi_j$ stands for a newly infected individual with $j$ partners at infection: its infector and $j-1$ susceptible partners.

The dominant eigenvalue of a matrix is its eigenvalue with the largest real part. The basic reproduction number $R_0$, in the sense of [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md), is the dominant eigenvalue of the next-generation matrix $T(-\Sigma)^{-1}$. The next-generation matrix on individuals is the $n \times n$ matrix $K_{\mathrm{ind}} = (k^{\mathrm{ind}}_{ij})_{i,j=1}^{n}$ whose entry $k^{\mathrm{ind}}_{ij}$ is the expected number of secondary cases with $i$ partners at infection caused by one newly infected individual that had $j$ partners at infection.

**Theorem.** With $R_0$ the dominant eigenvalue of $T(-\Sigma)^{-1}$, the same $R_0$ arises from the $n \times n$ next-generation matrix on individuals indexed by their number of partners at infection: $R_0$ is the dominant eigenvalue of $K_{\mathrm{ind}}$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Binding-site partnership network and its stationary degree distribution](binding-site-partnership-network-and-its-stationary-degree-distribution.md)

## Proof depends on

- [R0 from the 3x3 binding-site matrix K](r0-from-the-3x3-binding-site-matrix-k.md)
- [R0 from an explicit 2x2 matrix](r0-from-an-explicit-2x2-matrix.md)

## Sources

- K. Y. Leung, M. Kretzschmar, O. Diekmann, "SI infection on a dynamic partnership network: characterization of $R_0$", Journal of Mathematical Biology 71(1) (2015) 1–56, Section 5.4, Eq. (37), and Appendix E, <https://doi.org/10.1007/s00285-014-0808-5>, PMCID PMC4430681.
