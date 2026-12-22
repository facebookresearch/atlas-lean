# A translation generator for a cyclic extension of degree $p$

Suppose $L/K$ is a [cyclic](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) [Galois extension](../../finite-galois-extensions/galois-extension-characterization.md) of [fields](../../../../Algebra/rings-and-fields/field.md) of degree $p$ in characteristic $p>0$, and fix a generator $\sigma$ of $\operatorname{Gal}(L/K)$. There is an element $z\in L$ such that $\sigma(z)=z+1$ and $L=K(z)$ ([generated subfield](../../../extensions-and-closure/generated-subfield.md)). Its minimal [polynomial](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) over $K$ is $X^p-X-a$, where $a=z^p-z\in K$ is the value of the [Artin–Schreier map](artin-schreier-map.md) at $z$.

## Sources

- K. Conrad, [*Linear Independence of Characters*](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf), Theorem 5.13, converse and minimal-polynomial computation, p. 15.
- The Stacks Project, *Fields*, [Lemma 9.25.1 and proof (Tag 09DY)](https://stacks.math.columbia.edu/tag/09DY), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for a generator translated by $1$ and its parameter in the base field.
- [*Field Theory*, Math 552](https://web.math.utk.edu/~lfinotti/s08/m552/statements.pdf), University of Tennessee, Theorem 2.6.5(1), p. 26, for a field generator with an Artin–Schreier minimal polynomial; the prescribed translation by the chosen automorphism is in Conrad’s proof.
