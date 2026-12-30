# Conilpotent coaugmented dg coalgebras

Let $R$ be a commutative ring. Work with cochain complexes of $R$-modules indexed by $\mathbb Z$, with differentials of degree $+1$ and the tensor product of complexes, whose differential is $d(x\otimes y)=dx\otimes y+(-1)^{|x|}x\otimes dy$ on homogeneous elements. A *dg coalgebra* is an internal comonoid $(C,\Delta,\varepsilon)$ in this monoidal category: the coproduct $\Delta\colon C\to C\otimes C$ and the counit $\varepsilon\colon C\to R$ ($R$ in degree $0$) are chain maps, $\Delta$ is coassociative and $\varepsilon$ is a counit on both sides. A *coaugmentation* is a morphism of dg coalgebras $\eta\colon R\to C$ from the tensor unit with its canonical comonoid structure; then $\varepsilon\eta=\mathrm{id}_R$, and $1=\eta(1)$ satisfies $\Delta(1)=1\otimes 1$ and $d(1)=0$. A morphism of coaugmented dg coalgebras is a chain map commuting with the coproducts, the counits and the coaugmentations.

Let $\bar C=\ker\varepsilon$, so that $C=R\cdot 1\oplus\bar C$ and $d(\bar C)\subseteq\bar C$; this splitting makes $\bar C\otimes\bar C$ a direct summand of $C\otimes C$. The *reduced coproduct* $\bar\Delta\colon\bar C\to\bar C\otimes\bar C$ is

$$
\bar\Delta(x)=\Delta(x)-x\otimes 1-1\otimes x ,
$$

and its iterates $\bar\Delta^{(n)}\colon\bar C\to\bar C^{\otimes n}$ are $\bar\Delta^{(1)}=\mathrm{id}$ and $\bar\Delta^{(n+1)}=(\bar\Delta\otimes\mathrm{id}^{\otimes(n-1)})\circ\bar\Delta^{(n)}$. The coaugmented dg coalgebra $C$ is *conilpotent* when every $x\in\bar C$ has some $n\ge 1$ with $\bar\Delta^{(n)}(x)=0$. Equivalently, the increasing filtration $F_rC=R\cdot 1\oplus\ker\bar\Delta^{(r+1)}$, $r\ge 0$, has union $C$. The differential plays no role in this condition.

## Expansion

A good expansion first checks the definition of conilpotence against Chapter 1 of Loday and Vallette, where the section and page are still to be identified, in particular that the filtration by the kernels of the iterated reduced coproducts is the one used there. It then gives a page each to dg coalgebras with a coaugmentation, to the reduced coproduct with its coassociativity, and to conilpotence with its equivalent form by the filtration $F_rC$.

## Depends on

- [Cochain complexes](../complexes-and-homology/cochain-complex.md)
- [Tensor product of complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)
- [Internal comonoid structures](../../monoidal-categories/monoid-group-and-ring-objects/internal-comonoid-structures/statement.md)

## Proof depends on

None.

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 1 (coalgebras, coaugmentations and conilpotence), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
