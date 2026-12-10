# Linear-programming characterization of the classical secretary problem

Let $n\ge1$ distinct candidates arrive in uniformly random order, with no advice. Write $b_i(x)=(1-\sum_{j=1}^{i-1}x_j)/i$ for $1\le i\le n$, and let $V_n$ be the maximum of $\sum_{i=1}^n(i/n)x_i$ subject to $0\le x_i\le b_i(x)$. For any independent random seed with a fixed probability law, the optimal probability of hiring the best candidate using only the observed relative ranks and the seed equals $V_n$. Some maximising vector has a cutoff $1\le t\le n+1$ with $x_i=0$ for $i<t$ and $x_i=b_i(x)$ for $i\ge t$. There also exists a cutoff $1\le u\le n+1$ for which hiring the first record at or after $u$, or nobody if there is none, is admissible and attains $V_n$. As $n\to\infty$, $V_n\to 1/e$.

## Expansion

Statement prerequisites:

- [Secretary problems with advice](secretary-with-advice-model.md)

Proof prerequisites:

- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- Niv Buchbinder, Kamal Jain, Mohit Singh, "Secretary Problems via Linear Programming", Mathematics of Operations Research 39(1) (2014); IPCO (2010).
- Paul Dütting, Silvio Lattanzi, Renato Paes Leme, Sergei Vassilvitskii, "Secretaries with Advice", EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726.
