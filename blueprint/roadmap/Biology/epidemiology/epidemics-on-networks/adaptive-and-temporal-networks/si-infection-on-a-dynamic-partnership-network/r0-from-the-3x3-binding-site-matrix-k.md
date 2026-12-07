# R0 from the 3x3 binding-site matrix K

This page concerns a smaller next-generation matrix for an SI infection on a dynamic partnership network. It counts newly infected binding sites of only three types (free, occupied by a susceptible partner, occupied by an infectious partner), and the page asks how it relates to the basic reproduction number.

On the binding-site partnership network of [Binding-site partnership network and its stationary degree distribution](binding-site-partnership-network-and-its-stationary-degree-distribution.md), every individual has $n$ binding sites: its partnership capacity $n$ is the maximum number of partners it can have at the same time. Superimpose an SI infection transmitted within each susceptible–infected partnership at rate $\beta > 0$; infected individuals stay infectious until death. Track binding sites of infected individuals in the linearized (early-epidemic) system by state: $A$ (free), $B_k$ (occupied by a susceptible partner who has $k$ partners, $k = 1, \dots, n$), and $C$ (occupied by an infectious partner). Under the **mean field at distance one** closure, a susceptible partner of a newly infected individual is assumed to have $k$ partners with probability $Q_k$, the probability that an individual chosen by first sampling a partnership and then one of its two partners at random has $k$ partners. The linearized binding-site dynamics are $\dot X = (T + \Sigma)X$ on $X = (X_A, X_{B_1}, \dots, X_{B_n}, X_C)$, the fractions of the binding-site population in the states $A, B_1, \dots, B_n, C$, where $\Sigma$ collects transitions and deaths (a matrix with non-negative off-diagonal entries and invertible, with $-\Sigma^{-1} \ge 0$) and $T \ge 0$ collects transmissions. Every column of $T$ is $\beta\,\phi_j$ or $0$, with

$$\phi_j = (n-j)\,\psi_A + (j-1)\,\psi_B + \psi_C, \qquad \psi_A = e_A,\ \psi_B = (0, Q_1, \dots, Q_n, 0)^{\top},\ \psi_C = e_C,$$

describing the $n$ sites of an individual just infected while having $j$ partners. Here $e_A$ and $e_C$ are the unit vectors of the states $A$ and $C$. A binding site of type $B$ is one in a state $B_k$, with $k$ distributed as $Q_k$.

The dominant eigenvalue of a matrix is its eigenvalue with the largest real part. The basic reproduction number $R_0$, in the sense of [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md), is the dominant eigenvalue of the next-generation matrix $T(-\Sigma)^{-1}$.

**Theorem.** Define the $3\times 3$ matrix $K = (k_{xy})_{x,y\in\{A,B,C\}}$ by $T(-\Sigma)^{-1}\psi_y = \sum_x k_{xy}\psi_x$. Then $R_0$ is also the dominant eigenvalue of $K$; $k_{xy}$ is the expected number of newly infected binding sites of type $x$ produced by one newly infected binding site of type $y$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Binding-site partnership network and its stationary degree distribution](binding-site-partnership-network-and-its-stationary-degree-distribution.md)

## Proof depends on

None.

## Expansion

The range of $T$ is spanned by the three independent vectors $\psi_A, \psi_B, \psi_C$, so every eigenvector of $T(-\Sigma)^{-1}$ with nonzero eigenvalue lies in that span; writing $v = \sum_y w_y \psi_y$ turns $T(-\Sigma)^{-1}v = \lambda v$ into $K w = \lambda w$, so the nonzero spectra coincide.

## Sources

- K. Y. Leung, M. Kretzschmar, O. Diekmann, "SI infection on a dynamic partnership network: characterization of $R_0$", Journal of Mathematical Biology 71(1) (2015) 1–56, Section 5.3, Eq. (36), Theorem 2, <https://doi.org/10.1007/s00285-014-0808-5>, PMCID PMC4430681.
