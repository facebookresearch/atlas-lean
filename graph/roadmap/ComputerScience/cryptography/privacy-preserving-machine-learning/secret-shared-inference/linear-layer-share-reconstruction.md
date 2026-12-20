# Reconstruction of preprocessed linear-layer shares

Let $R$ be a finite ring, $n\ge 1$ an integer, $M\in R^{n\times n}$, and $x,r,s\in R^n$ column vectors. Suppose the client has stored $Mr-s$ and the server has stored $s$. If the server receives the masked input $x-r$, its output $M(x-r)+s$ and the client’s stored value reconstruct $Mx$ as two additive shares:

$$
(Mr-s)+\bigl(M(x-r)+s\bigr)=Mx.
$$

For each $1\le j\le n$, matrix multiplication uses $(Mv)_j=\sum_{k=1}^n M_{jk}v_k$ for $v\in R^n$, and vector addition and subtraction are coordinatewise. The identity holds for every choice of the masks $r$ and $s$.

## Depends on

- [Additive $n$-out-of-$n$ secret sharing](../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/additive-secret-sharing.md)

## Proof depends on

None.

## Sources

- Pratyush Mishra, Ryan Lehmkuhl, Akshayaram Srinivasan, Wenting Zheng, and Raluca Ada Popa, "Delphi: A Cryptographic Inference Service for Neural Networks", 29th USENIX Security Symposium (2020), proceedings version, https://files.usenix.org/s3fs-public/cdn/sec20-mishra_0.pdf, §4.2.2, linear-layer step, p. 2510; Figure 5, step 1, p. 2511.
