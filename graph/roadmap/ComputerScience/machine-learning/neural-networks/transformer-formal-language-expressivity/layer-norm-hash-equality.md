# Equality test by the inner product of layer-norm hashes

Let $q,k$ be real numbers and write $\phi_x=\phi(x,1)$ for the scalar
layer-norm hash. In $\mathbb R^4$ with its Euclidean inner product,

$$
\langle\phi_q,\phi_k\rangle=1\quad\Longleftrightarrow\quad q=k.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Layer-norm hash of two real numbers](layer-norm-hash.md)

## Proof depends on

- [Layer normalization to a centered unit vector](centered-unit-layer-norm.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §3.1, Lemma 2, p. 6, and Appendix C, pp. 13 and 14.
