---
declaration: def
---

# The cross-coordinate stage kernels

For $i_n=(i_n^0,i_n^1)$, define $W_n(i_n,i_{n+1};j_n,j_{n+1})=q_n^{-1}V_{i_{n+1}}^{(n)}(j_n^1,i_n^0)V_{j_{n+1}}^{(n)}(i_n^1,j_n^0)$, and $Y_n(i_n,j_n)=q_n^{-1}V_\star^{(n)}(j_n^1,i_n^0)V_\star^{(n)}(i_n^1,j_n^0)$. These are real symmetric kernels. The matrix $Y_n$ is a selfadjoint unitary fixing the constant vector.

## Construction

Exchanging row and column indices exchanges the two factors. The matrix $Y_n$ is the coordinate swap followed by $V_\star^{\mathsf T}/\sqrt{q_n}$ and $V_\star/\sqrt{q_n}$ on the two coordinates. Hadamard orthogonality gives its inverse, and the common row and column sums give its action on constants.

## Depends on

- [Hadamard data at every stage](../hadamard-and-partition-data/stage-hadamard-data.md)
- [The cylinder-function Hilbert space](../matrix-and-hilbert-foundations/cylinder-hilbert-space.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), W_n and Y_n formulas, original scan printed p96.
