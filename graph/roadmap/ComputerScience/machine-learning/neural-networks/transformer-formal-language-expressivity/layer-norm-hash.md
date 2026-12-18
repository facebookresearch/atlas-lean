# Layer-norm hash of two real numbers

The layer-norm hash is the real vector

$$
\phi(x,y)=N((x,y,-x,-y)),
$$

where $N$ subtracts the coordinate mean and divides by the Euclidean norm
of the centered vector. The source states this for all $x,y\in\mathbb R$; this page takes the
domain $(x,y)\ne(0,0)$, on which the normalization is defined. For a scalar
$x\in\mathbb R$ write $\phi_x=\phi(x,1)$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Layer normalization to a centered unit vector](centered-unit-layer-norm.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §3.1, Definition 3 and notation following it, p. 6.
