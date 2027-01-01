# Twisted tensor product along a twisting cochain

Let $K$ be a field, $C$ a coaugmented dg coalgebra, $A$ an augmented dg algebra and $\tau\colon C\to A$ a twisting cochain. The *twisted tensor product* $C\otimes_\tau A$ is the graded vector space $C\otimes A$ with differential $d_{C\otimes A}+d_\tau$, where $d_{C\otimes A}(c\otimes a)=dc\otimes a+(-1)^{|c|}c\otimes da$ is the differential of the tensor product of complexes and, writing $\Delta(c)=\sum c_{(1)}\otimes c_{(2)}$ with homogeneous terms,

$$
d_\tau(c\otimes a)=\sum(-1)^{|c_{(1)}|}\,c_{(1)}\otimes\tau(c_{(2)})\,a ,
$$

that is, $d_\tau=(\mathrm{id}_C\otimes\mu_A)\circ(\mathrm{id}_C\otimes\tau\otimes\mathrm{id}_A)\circ(\Delta\otimes\mathrm{id}_A)$ with Koszul signs. Then $(d_{C\otimes A}+d_\tau)^2=0$, and $\varepsilon_C\otimes\varepsilon_A\colon C\otimes_\tau A\to K$ is a chain map to $K$ in degree $0$. The twisted tensor product is called *acyclic* when this chain map is a quasi-isomorphism.

## Expansion

A good expansion first checks the twisted differential against Chapter 2 of Loday and Vallette, where the section and page are still to be identified, with its signs translated to the cohomological grading used here and with the order of the factors $C\otimes A$. It then separates the definition of $d_\tau$ from the proof that the total differential squares to zero, which uses the twisting equation.

## Depends on

- [Universal twisting cochains of the bar and cobar constructions](universal-twisting-cochains.md)
- [Conilpotent coaugmented dg coalgebras](conilpotent-dg-coalgebra.md)
- [DG algebras](../../../Algebra/not-yet-classified/dgalgebra.md)
- [Tensor product of complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)
- [Quasi-isomorphisms of complexes](../complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)

## Proof depends on

None.

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 2 (twisted tensor product), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
