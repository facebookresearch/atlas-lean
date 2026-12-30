# Bar construction of an augmented dg algebra

Let $K$ be a field and $A$ a dg algebra over $K$, an internal monoid $(A,\mu,u)$ in cochain complexes of $K$-vector spaces, with $ab=\mu(a\otimes b)$ and $1=u(1)$, together with an augmentation $\varepsilon\colon A\to K$, a morphism of dg algebras to $K$ in degree $0$. Put $\bar A=\ker\varepsilon$, a subcomplex closed under products, so that $A=K\cdot 1\oplus\bar A$. Let $s\bar A=\bar A[1]$ be the shift, with $(s\bar A)^n=\bar A^{n+1}$; write $sa$ for $a\in\bar A$ viewed in $s\bar A$, of degree $|a|-1$, and $[a_1|\cdots|a_n]$ for $sa_1\otimes\cdots\otimes sa_n$.

The *bar construction* $BA$ is the tensor coalgebra $T^c(s\bar A)$, with its deconcatenation coproduct, counit and coaugmentation, and with the differential $d_B=d_1+d_2$, where $d_B(1)=0$ and, writing $\epsilon_i=\sum_{j<i}(|a_j|-1)$,

$$
d_1[a_1|\cdots|a_n]=-\sum_{i=1}^{n}(-1)^{\epsilon_i}[a_1|\cdots|da_i|\cdots|a_n],
$$

$$
d_2[a_1|\cdots|a_n]=\sum_{i=1}^{n-1}(-1)^{\epsilon_i+|a_i|}[a_1|\cdots|a_{i-1}|a_ia_{i+1}|a_{i+2}|\cdots|a_n].
$$

These are the coderivations of degree $+1$ whose projections to $s\bar A$ are $sa\mapsto -s(da)$ on words of length one and $sa\otimes sb\mapsto(-1)^{|a|}s(ab)$ on words of length two, and zero on all other lengths. Then $d_B\circ d_B=0$, and $BA$ is a conilpotent coaugmented dg coalgebra. A morphism $\phi\colon A\to A'$ of augmented dg algebras induces the morphism of coaugmented dg coalgebras $B\phi[a_1|\cdots|a_n]=[\phi(a_1)|\cdots|\phi(a_n)]$.

## Expansion

A good expansion first checks the bar construction against Chapter 2 of Loday and Vallette, where the section and page are still to be identified, with its signs translated to the cohomological grading used here. It then separates the coalgebra and its coderivation, the proof of $d_B\circ d_B=0$ from the Leibniz rule and associativity, and functoriality in $A$.

## Depends on

- [DG algebras](../../../Algebra/not-yet-classified/dgalgebra.md)
- [Internal monoid structures](../../monoidal-categories/monoid-group-and-ring-objects/internal-monoid-structures/statement.md)
- [The shift on a cochain complex](homotopy-category-of-complexes/integer-shifts-of-cochain-complexes/the-shift-on-a-cochain-complex.md)
- [Tensor coalgebra of a graded module](tensor-coalgebra.md)
- [Conilpotent coaugmented dg coalgebras](conilpotent-dg-coalgebra.md)
- [Tensor product of complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)

## Proof depends on

- [Cofreeness of the tensor coalgebra among conilpotent coalgebras](tensor-coalgebra-cofreeness.md)

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 2 (bar construction of an augmented dg algebra), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
