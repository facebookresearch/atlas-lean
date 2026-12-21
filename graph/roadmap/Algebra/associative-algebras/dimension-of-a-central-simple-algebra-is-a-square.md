# The dimension of a central simple algebra is a square

Let $k$ be a field and $A$ a finite-dimensional central simple $k$-algebra. Then $\dim_k A = n^2$ for some integer $n$. In
particular, a division ring $D$ that is finite-dimensional over its center $Z$ has $\dim_Z D = m^2$ for some $m$, as $D$ is a
central simple $Z$-algebra.

Proof. Let $\bar k$ be an algebraic closure of $k$. By
[Tensor products with a central simple algebra are simple](tensor-products-with-central-simple-algebras-are-simple.md), the
$\bar k$-algebra $\bar k \otimes_k A$ is simple, of dimension $\dim_k A$ over $\bar k$. By Wedderburn's theorem a finite-dimensional
simple algebra over an algebraically closed field is a matrix algebra $M_n(\bar k)$, of dimension $n^2$.

## Expansion

Statement prerequisites:

- [Field](../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

Proof prerequisites:

- [Tensor products with a central simple algebra are simple](tensor-products-with-central-simple-algebras-are-simple.md)
- [Every field has an algebraic closure](../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter IV, Corollary 2.16 ("For a central simple algebra A over k, [A : k] is
  a square") and its proof, p. 131.
