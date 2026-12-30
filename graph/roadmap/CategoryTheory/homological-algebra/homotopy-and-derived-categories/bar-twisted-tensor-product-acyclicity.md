# Acyclicity of the bar twisted tensor product

Let $K$ be a field and $A$ an augmented dg algebra, with bar construction $BA$ and universal twisting cochain $\pi_A\colon BA\to A$. The twisted tensor product $BA\otimes_{\pi_A}A$ is acyclic: the chain map $\varepsilon_{BA}\otimes\varepsilon_A\colon BA\otimes_{\pi_A}A\to K$ is a quasi-isomorphism. Here the twisting term is $d_{\pi_A}(1\otimes a)=0$ and, for $n\ge 1$,

$$
d_{\pi_A}([a_1|\cdots|a_n]\otimes a)=(-1)^{\epsilon_n}[a_1|\cdots|a_{n-1}]\otimes a_na,\qquad \epsilon_n=\sum_{j<n}(|a_j|-1).
$$

## Expansion

A good expansion first checks the statement and the sign of the twisting term against Chapter 2 of Loday and Vallette, where the section and page are still to be identified, and against the ungraded bar resolution in Chapter 8 of Weibel. It then has a page for a contracting homotopy of $BA\otimes_{\pi_A}A$ relative to $K$, with its signs.

## Depends on

- [Bar construction of an augmented dg algebra](bar-construction-of-a-dg-algebra.md)
- [Universal twisting cochains of the bar and cobar constructions](universal-twisting-cochains.md)
- [Twisted tensor product along a twisting cochain](twisted-tensor-product.md)
- [Quasi-isomorphisms of complexes](../complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)

## Proof depends on

- [Homotopy equivalence](homotopy-category-of-complexes/chain-homotopy-equivalence.md)

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 2 (acyclicity of the twisted tensor product of the bar construction), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, Chapter 8 (bar resolution of an augmented algebra, ungraded case), [book](https://doi.org/10.1017/CBO9781139644136) (not read; unverified).
