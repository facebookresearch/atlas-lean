# Positive rescaling in a layer-norm hash

For $x\in\mathbb R$ and $s\in\mathbb R$ with $s>0$, the layer-norm hash
satisfies

$$
\phi(x/s,1/s)=\phi_x,
$$

where $\phi_x=\phi(x,1)$. The equality is in real Euclidean four-space.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Layer-norm hash of two real numbers](layer-norm-hash.md)

## Proof depends on

- [Layer normalization to a centered unit vector](centered-unit-layer-norm.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §3.1, Lemma 1, p. 6, and Appendix C, p. 13.
