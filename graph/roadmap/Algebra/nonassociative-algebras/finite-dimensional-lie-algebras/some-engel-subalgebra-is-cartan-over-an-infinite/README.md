# Some Engel subalgebra is Cartan over an infinite field

Let $L$ be a finite-dimensional Lie algebra over an infinite field $K$. There exists an element $x\in L$ for which the Engel subalgebra $E(x)$ is a Cartan subalgebra. Here $E(x)$ consists of the vectors killed by some power of $\operatorname{ad}(x):y\mapsto[x,y]$. Being Cartan means that $E(x)$ is nilpotent and is its own normalizer, the set of $z\in L$ with $[z,E(x)]\subseteq E(x)$.

## Idea

For $x=0$, the adjoint map kills every vector, so $E(0)=L$; this need not be a Cartan subalgebra. The choice of $x$ is the point: a suitable adjoint operator isolates a nilpotent subalgebra without leaving any extra element in its normalizer.

Source: Mathlib, [`LieAlgebra.exists_isCartanSubalgebra_engel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanExists.lean#L373 "LieAlgebra.exists_isCartanSubalgebra_engel").

## Statements

- [Some Engel subalgebra is Cartan over an infinite field](statement.md)
