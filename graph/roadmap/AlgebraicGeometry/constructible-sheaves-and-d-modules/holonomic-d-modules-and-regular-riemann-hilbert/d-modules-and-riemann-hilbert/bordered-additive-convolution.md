# Additive convolution on bordered derived ind-sheaves

Let $X$ be a complex manifold, let $P=\mathbb P^1(\mathbb R)$ with affine chart $\mathbb R$, and write $\mathbb R_\infty=(\mathbb R,P)$. Set $N_\infty=(X\times\mathbb R,X\times P)$ and $M_\infty=(X\times\mathbb R^2,X\times P\times P)$. For $j=1,2$, let $q_j:M_\infty\to N_\infty$ send $(x,t_1,t_2)$ to $(x,t_j)$, and let $\mu:M_\infty\to N_\infty$ send it to $(x,t_1+t_2)$. The $q_j$ extend to the ambient spaces; their inverse images are computed by pulling back ambient representatives and taking bordered classes. For $\mu$, the graph closure has equal $X$-coordinates and is closed in the product of the ambient source with the compact space $P$, so its projection to the ambient source is proper.

For $A,B\in D^b(I\mathbb C_{N_\infty})$, their additive convolution on the bordered category is

$$
A\stackrel{+}{\otimes}B=R\mu_{!!}\bigl(q_1^{-1}A\otimes_{\mathbb C}^L q_2^{-1}B\bigr),
$$

where $R\mu_{!!}$ is bordered proper direct image and the tensor inside it is the ordinary derived tensor product of ind-sheaves over $\mathbb C$.

## Depends on

- [Proper direct image of bordered ind-sheaves](bordered-ind-sheaf-proper-image.md)
- [Ind Sheaf](../../ind-sheaves-and-their-operations/compact-support-ind-sheaves/ind-sheaf.md)
- [Enhanced Space](../../bordered-spaces-and-enhanced-ind-sheaves/enhanced-ind-quotient-models/enhanced-space.md)
- [Tensor Source](../../ind-sheaves-and-their-operations/bounded-ind-operation-sources/tensor-source.md)

## Proof depends on

None.

## Sources

- Andrea D'Agnolo and Masaki Kashiwara, "Riemann–Hilbert correspondence for holonomic D-modules", Publications Mathématiques de l'IHÉS 123 (2016), 69–197, doi:10.1007/s10240-015-0076-y; arXiv:1311.2374v2, Lemma 3.3.12(ii), Notation 4.1.1, morphisms (4.1.1), and Definition 4.1.2.
