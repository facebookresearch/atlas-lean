# The tensor of a basis and its dual corresponds to the identity

Let $k$ be a [field](../../../rings-and-fields/field.md) of characteristic zero and $V$ a [finite-dimensional](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) vector space over $k$ of dimension $n$. Write $V^\vee$ for the vector space of $k$-[linear maps](../../../modules/linear-map.md) from $V$ to $k$, and $\operatorname{End}_k(V)$ for the vector space of $k$-linear maps from $V$ to itself. The tensor product is taken over $k$. Let $e_1,\ldots,e_n$ be a basis of $V$ and $f_1,\ldots,f_n$ its [dual basis](../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/dual-basis.md) in $V^\vee$, so that $f_i(e_j)=\delta_{ij}$, where $\delta_{ij}$ is $1$ when $i=j$ and $0$ otherwise.

Under the [tensor–endomorphism isomorphism](tensor-endomorphism-identification.md)

$$
\Phi \colon V \otimes_k V^\vee \longrightarrow \operatorname{End}_k(V),
\qquad
\Phi(v \otimes f)(w)=f(w)v,
$$

for $v,w \in V$ and $f \in V^\vee$, the tensor of the basis and its dual, summed over the basis, corresponds to the identity map:

$$
\Phi\left(\sum_{i=1}^{n} e_i \otimes f_i\right)=\mathrm{id}_V.
$$

Here $\mathrm{id}_V$ is the identity map on $V$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Dual basis with respect to a perfect pairing](../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/dual-basis.md)
- [Linear map](../../../modules/linear-map.md)
- [The tensor–endomorphism identification](tensor-endomorphism-identification.md)

## Proof depends on

None.

## Expansion

- Prove that $\Phi\left(\sum_{i=1}^{n} e_i\otimes f_i\right)=\mathrm{id}_V$ (stated without proof in Milne, Chapter I, §5, proof of Proposition 5.17, equation (37), p. 51).

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §5, proof of Proposition 5.17, equation (37), p. 51.
