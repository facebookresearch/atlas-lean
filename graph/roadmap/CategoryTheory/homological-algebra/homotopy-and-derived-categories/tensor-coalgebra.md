# Tensor coalgebra of a graded module

Let $R$ be a commutative ring and $V=(V^n)_{n\in\mathbb Z}$ a graded $R$-module, regarded as a cochain complex with zero differential. The *tensor coalgebra* of $V$ is

$$
T^c(V)=\bigoplus_{n\ge 0}V^{\otimes n},\qquad V^{\otimes 0}=R,
$$

with tensor products over $R$, graded by total degree, where $[v_1|\cdots|v_n]$ denotes $v_1\otimes\cdots\otimes v_n$ and the empty word, which spans $V^{\otimes 0}$, is written $1$. Its coproduct is deconcatenation, with no signs,

$$
\Delta[v_1|\cdots|v_n]=\sum_{i=0}^{n}[v_1|\cdots|v_i]\otimes[v_{i+1}|\cdots|v_n],
$$

its counit is the projection onto $V^{\otimes 0}=R$ and its coaugmentation is the inclusion of $V^{\otimes 0}$. With zero differential this is a conilpotent coaugmented dg coalgebra: the kernel of the counit is $\bigoplus_{n\ge 1}V^{\otimes n}$, the reduced coproduct of a word of length $n$ is $\sum_{i=1}^{n-1}[v_1|\cdots|v_i]\otimes[v_{i+1}|\cdots|v_n]$, the sum of its splittings into two nonempty words, and $\bar\Delta^{(m)}$ vanishes on words of length less than $m$.

## Expansion

A good expansion first checks the deconcatenation coproduct, the counit and the coaugmentation against Chapter 1 of Loday and Vallette, where the section and page are still to be identified. It then separates the coalgebra structure on $T^c(V)$ from the formula for the iterated reduced coproducts, which gives conilpotence.

## Depends on

- [Conilpotent coaugmented dg coalgebras](conilpotent-dg-coalgebra.md)
- [Tensor product of complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)

## Proof depends on

None.

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 1 (tensor coalgebra), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
