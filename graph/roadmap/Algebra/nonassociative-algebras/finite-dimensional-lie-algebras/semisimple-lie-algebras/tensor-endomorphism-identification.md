# The tensor–endomorphism identification

Let $k$ be a [field](../../../rings-and-fields/field.md) of characteristic zero and $V$ a [finite-dimensional](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) vector space over $k$. Write $V^\vee$ for its dual vector space, consisting of the $k$-[linear maps](../../../modules/linear-map.md) from $V$ to $k$, and $\operatorname{End}_k(V)$ for the vector space of $k$-linear maps from $V$ to itself. The tensor product is taken over $k$.

The $k$-linear map

$$
\Phi \colon V \otimes_k V^\vee \longrightarrow \operatorname{End}_k(V),
\qquad
\Phi(v \otimes f)(w) = f(w)v
$$

for $v,w \in V$ and $f \in V^\vee$ is an isomorphism.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linear map](../../../modules/linear-map.md)

## Proof depends on

None.

## Expansion

- Prove that $\Phi$ is an isomorphism (stated without proof in Milne, Chapter I, §5, proof of Proposition 5.17, before equation (37), p. 51).

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §5, proof of Proposition 5.17, before equation (37), p. 51.
