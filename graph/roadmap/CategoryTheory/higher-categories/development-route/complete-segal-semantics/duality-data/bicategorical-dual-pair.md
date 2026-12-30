# Dual pairs in a monoidal bicategory

Let $M$ be a monoidal bicategory, that is, an algebraic tricategory with one object. Work in a fixed universe. Write $I$ for the tensor unit, $a$ for the associator, and $\ell,r$ for the left and right unitors. A superscript $\bullet$ denotes the chosen inverse in a constraint adjoint equivalence.

A dual pair consists of two objects $d,x$ of $M$, two one-cells

$$
e:d\otimes x\to I,\qquad c:I\to x\otimes d,
$$

and two invertible two-cells $\alpha:S_d\Rightarrow 1_d$ and $\beta:S_x\Rightarrow 1_x$, called cusp isomorphisms. Here $1_z$ is the identity one-cell of $z$. The source $S_d$ of the first cusp is the composite

$$
d\xrightarrow{r_d^\bullet}d\otimes I
\xrightarrow{1_d\otimes c}d\otimes(x\otimes d)
\xrightarrow{a_{d,x,d}^\bullet}(d\otimes x)\otimes d
\xrightarrow{e\otimes 1_d}I\otimes d
\xrightarrow{\ell_d}d .
$$

The source $S_x$ of the second cusp is the composite

$$
x\xrightarrow{\ell_x^\bullet}I\otimes x
\xrightarrow{c\otimes 1_x}(x\otimes d)\otimes x
\xrightarrow{a_{x,d,x}}x\otimes(d\otimes x)
\xrightarrow{1_x\otimes e}x\otimes I
\xrightarrow{r_x}x .
$$

## Depends on

- [Bicategory](../../bicategories-and-two-cells.md)
- [Pseudofunctor](../../pseudofunctors-transformations.md)
- [Adjoint equivalence in a bicategory](../../bicategorical-prerequisites/adjoint-equivalences.md)
- [Tricategories and the boundary of strictification](../../tricategories-gray-boundary.md)

## References

- Piotr Pstrągowski, [*On dualizable objects in monoidal bicategories*](https://tac.mta.ca/tac/volumes/38/9/38-09.pdf#page=8), *Theory and Applications of Categories* 38 (2022), 257–310. Published version: §§1.4–1.5 (pp. 259–260) and Definition 3.3 (pp. 264–265), with $L=d$ and $R=x$.
