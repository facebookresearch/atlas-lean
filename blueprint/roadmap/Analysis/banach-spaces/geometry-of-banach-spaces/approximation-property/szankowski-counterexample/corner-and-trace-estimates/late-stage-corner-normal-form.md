---
declaration: theorem
---

# The late-stage corner tensor normal form

For $m>n\ge2$, the family $\Omega_h$, under common row and column phase maps and zero extension, has form $Q_n^{-1}e_{\alpha,\beta}\otimes(P_SV_h^{(n)}P_A)\otimes(DO_{n+1}^mP_h)$. The tail diagonal isometry $D$ is common to $h$, and $P_h$ has rank $(Q_m/(Q_nq_{n+1}))^2$.

## Proof sketch

Separate fixed-prefix, current-coordinate and tail factors in the kernel. The previous $W$ factor contributes current row-column phases. The current factor contributes $V_h$ and the common tail-row phase $V_{i_{n+1}}^{(n)}(f,e)$. Scalar factors multiply to $Q_n^{-1}$. The tail is $O_{n+1}^m$ restricted to the input child $h$. The remaining tail coordinates count the displayed rank.

## Depends on

- [Finite matrices representing the grouped sums](grouped-finite-corner-matrices.md)

## Proof depends on

- [The finite stage kernels O and U](../tensor-certificate-construction/finite-stage-kernels.md)
- [Controlled-Hadamard factorization proves unitarity](../tensor-certificate-construction/controlled-hadamard-unitarity.md)
- [Strict matrix equivalence preserves the two norms](../matrix-and-hilbert-foundations/strict-matrix-equivalence.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Case1,(4.2)–(4.3) and Sublemma3, printed pp101/103.
