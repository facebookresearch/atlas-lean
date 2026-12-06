# Approximate Growth Rate

For a random `n × n` real matrix `A` with law `μ`, a number `λ` and vectors `w`, `v`, the
approximate growth rate is `log λ − Σ_{i,j,k,l} v_i w_j v_k w_l Cov(A_ij, A_kl) / (2λ²(v·w)²)`,
that is `log λ − (v⊗v)ᵀ C (w⊗w) / (2λ²(v·w)²)` with `C` the covariance tensor. Price and Jones
(2020), Eq. (12), give it for `λ`, `w` and `v` the dominant eigenvalue and the right and left
eigenvectors of the mean matrix, without the serial autocorrelation term of Tuljapurkar's
approximation. It is a defined approximation, not the exact growth limit.
