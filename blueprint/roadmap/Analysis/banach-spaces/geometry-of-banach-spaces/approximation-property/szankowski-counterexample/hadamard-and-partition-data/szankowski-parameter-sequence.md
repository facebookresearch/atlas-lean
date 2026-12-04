# A concrete Szankowski parameter sequence

For \(n\ge1\), set \(p_n=(n+4)^2\), \(q_n=2^{16p_n}\), \(K_n=[q_n]^2\), \(D_n=\prod_{k=1}^nK_k\), and \(Q_n=\prod_{k=1}^nq_k\). Then \(|D_n|=Q_n^2\), \(q_{n+1}<q_n^2\), \(q_n/n^k\to\infty\) for every fixed integer \(k\ge0\), and \(\sum_n q_n^{-1/32}<\infty\). Put \(D_0=\{\ast\}\), \(Q_0=1\).

## Construction

The exponent difference \(2p_n-p_{n+1}=n^2+6n+7\) is positive. Since \(2^n\ge n+1\), the quadratic exponent makes \(q_n\ge(n+1)^n\), which gives the stated growth. Also \(q_n^{-1/32}=2^{-p_n/2}\le2^{-n}\), so the error series is bounded by a geometric series. This is an explicit choice satisfying the paper's parameter conditions.

## Depends on

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Parameter conditions(2.4)–(2.6), printed p95.
