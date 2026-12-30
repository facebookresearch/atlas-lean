# Cobar construction of a coaugmented dg coalgebra

Let $K$ be a field and $C$ a coaugmented dg coalgebra with counit $\varepsilon$, $\bar C=\ker\varepsilon$ and reduced coproduct $\bar\Delta$; write $\bar\Delta(c)=\sum c_{(1)}\otimes c_{(2)}$ with homogeneous terms. Let $s^{-1}\bar C=\bar C[-1]$ be the shift, with $(s^{-1}\bar C)^n=\bar C^{n-1}$; write $s^{-1}c$ for $c\in\bar C$ viewed there, of degree $|c|+1$.

The *cobar construction* $\Omega C$ is the tensor algebra $T(s^{-1}\bar C)=\bigoplus_{n\ge 0}(s^{-1}\bar C)^{\otimes n}$ with the concatenation product, unit $1\in(s^{-1}\bar C)^{\otimes 0}=K$ and augmentation the projection onto $(s^{-1}\bar C)^{\otimes 0}$. Its differential $d_\Omega$ is the derivation of degree $+1$, so $d_\Omega(xy)=d_\Omega(x)\,y+(-1)^{|x|}x\,d_\Omega(y)$, with $d_\Omega(1)=0$ and

$$
d_\Omega(s^{-1}c)=-s^{-1}(dc)-\sum(-1)^{|c_{(1)}|}\,s^{-1}c_{(1)}\otimes s^{-1}c_{(2)}\qquad(c\in\bar C).
$$

On a word, $d_\Omega(s^{-1}c_1\otimes\cdots\otimes s^{-1}c_n)=\sum_{i=1}^{n}(-1)^{\sum_{j<i}(|c_j|+1)}\,s^{-1}c_1\otimes\cdots\otimes d_\Omega(s^{-1}c_i)\otimes\cdots\otimes s^{-1}c_n$. Then $d_\Omega\circ d_\Omega=0$, so $\Omega C$ is an augmented dg algebra. A morphism $\psi\colon C\to C'$ of coaugmented dg coalgebras induces the morphism of augmented dg algebras $\Omega\psi$ with $\Omega\psi(s^{-1}c)=s^{-1}\psi(c)$.

## Expansion

A good expansion first checks the cobar construction against Chapter 2 of Loday and Vallette, where the section and page are still to be identified, with its signs translated to the cohomological grading used here. It then separates the derivation of a tensor algebra with given values on the generators, the proof of $d_\Omega\circ d_\Omega=0$ from coassociativity and the compatibility of $\Delta$ with $d$, and functoriality in $C$.

## Depends on

- [Conilpotent coaugmented dg coalgebras](conilpotent-dg-coalgebra.md)
- [The shift on a cochain complex](homotopy-category-of-complexes/integer-shifts-of-cochain-complexes/the-shift-on-a-cochain-complex.md)
- [Tensor product of complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)
- [DG algebras](../../../Algebra/not-yet-classified/dgalgebra.md)

## Proof depends on

None.

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 2 (cobar construction of a coaugmented dg coalgebra), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
