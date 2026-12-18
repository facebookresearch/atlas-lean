# Layer normalization to a centered unit vector

For an integer $m\ge 1$ and $u\in\mathbb R^m$, write
$\bar u=m^{-1}\sum_{j=1}^m u_j$ and let $\mathbf 1$ have all entries one.
The layer normalization used here is the partial map

$$
N(u)=\frac{u-\bar u\mathbf 1}{\lVert u-\bar u\mathbf 1\rVert_2}.
$$

The source does not say what happens when the denominator is zero; this
page takes the domain to be the vectors with nonzero denominator, so $N$
has no value on a constant vector. The norm is Euclidean.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §3.1, p. 6, before Definition 3.
