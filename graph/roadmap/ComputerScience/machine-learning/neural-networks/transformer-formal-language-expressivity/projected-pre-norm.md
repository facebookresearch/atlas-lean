# Projected pre-norm

Let $m$ be a positive integer. For a linear map
$M:\mathbb R^m\to\mathbb R^m$, the input supplied to a sublayer by
**projected pre-norm** at $v\in\mathbb R^m$ is $N(Mv)$, where $N$ centers
its argument and divides by the Euclidean norm of the centered vector.
This formula is defined when $Mv$ is not constant across coordinates.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Layer normalization to a centered unit vector](centered-unit-layer-norm.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, Appendix A.1, Definition 4, p. 11, and §3.1, p. 6.
