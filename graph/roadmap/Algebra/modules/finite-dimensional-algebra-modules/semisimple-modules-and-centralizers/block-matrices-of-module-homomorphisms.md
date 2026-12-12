# Block matrices of homomorphisms between finite direct sums of modules

Let $A$ be a finite-dimensional unital algebra over a field $F$. Suppose $M=\bigoplus_{j=1}^n M_j$ and $N=\bigoplus_{i=1}^m N_i$ are left $A$-modules of finite dimension over $F$. Sending $u:M\to N$ to its component maps $u_{ij}:M_j\to N_i$ is an $F$-linear isomorphism

$$\operatorname{Hom}_A(M,N)\simeq\prod_{i,j}\operatorname{Hom}_A(M_j,N_i).$$

A block matrix acts by $(x_j)_j\mapsto(\sum_j u_{ij}(x_j))_i$. For the same decomposition in source and target, composition corresponds to matrix multiplication. In particular, $\operatorname{End}_A(M_0^{\oplus m})\simeq M_m(\operatorname{End}_A(M_0))$ as $F$-algebras.

## Expansion

Statement prerequisites:

- [Module over a semiring](../../module.md)
- [Linear map](../../linear-map.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Sources

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01, Chapter 7, conventions on p. 101 and numbered observation 7.34, pp. 112–113, equations (31)–(32).
