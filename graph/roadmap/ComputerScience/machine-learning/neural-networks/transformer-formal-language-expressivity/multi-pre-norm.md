# Multi-pre-norm

Take positive integers $m,k$ with $k\mid m$ and linear maps
$M_j:\mathbb R^m\to\mathbb R^{m/k}$ for $1\le j\le k$. For an input
$v\in\mathbb R^m$, **multi-pre-norm** supplies the sublayer with the
concatenation, in order, of the $k$ vectors

$$
N(M_1v),\ldots,N(M_kv).
$$

Here $N$ centers a vector and scales it to Euclidean norm one. Each
block must be nonconstant before normalization. In particular, the
formula has empty domain for blocks of length one.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Layer normalization to a centered unit vector](centered-unit-layer-norm.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, Appendix A.1, Definition 5, p. 12, and §3.1, p. 6.
