---
declaration: theorem
---

# Controlled-Hadamard factorization proves unitarity

Every $O_l^s$ and $U_{s,t}$ is a real symmetric orthogonal matrix and fixes the constant vector.

## Proof sketch

For $l\le k<s$, define $\Gamma_k$ by the coefficient $q_k^{-1/2}V_{i_{k+1}}^{(k)}(j_k^1,i_k^0)$ when $i_k^1=j_k^0$ and all other coordinates agree. It is a coordinate swap and a controlled normalized Hadamard transpose, hence orthogonal and constant-preserving. Let $T$ swap coordinates before $s$ and act by $Y_s$ at $s$. Expanding entries gives $O_l^s=\Gamma_l\cdots\Gamma_{s-1}T\Gamma_{s-1}^{\mathsf T}\cdots\Gamma_l^{\mathsf T}$. This proves the assertions; tensor the remaining $Y$ factors for $U$.

## Depends on

- [The finite stage kernels O and U](finite-stage-kernels.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Proposition and explicit Gamma/T factorization, original scan printed p102.
