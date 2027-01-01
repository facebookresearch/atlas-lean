# Gaussian population tangent Gram matrix for two-layer ReLU

Let $d,n$ be positive integers and $x_1,\ldots,x_n\in\mathbb R^d$. Let $g$ have the centered Gaussian law with identity covariance on $\mathbb R^d$. The Gaussian population counterpart of the first-layer empirical tangent Gram matrix is $H^\infty\in\mathbb R^{n\times n}$, with entries, for $1\le i,j\le n$,

$$
H^\infty_{ij}=\langle x_i,x_j\rangle\,\mathbb P\bigl(\langle g,x_i\rangle\ge 0,\ \langle g,x_j\rangle\ge 0\bigr),
$$

where the inner product is Euclidean and the probability is with respect to $g$.

## Depends on

- [Empirical tangent Gram matrix for a two-layer ReLU network](empirical-relu-tangent-gram.md)

## Proof depends on

None.

## Sources

- Simon S. Du, Xiyu Zhai, Barnabás Póczos, and Aarti Singh, "Gradient Descent Provably Optimizes Over-parameterized Neural Networks," ICLR (2019), arXiv:1810.02054v2, Section 3, Assumption 3.1, p. 4.
